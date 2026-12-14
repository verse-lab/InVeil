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

-- lemma module CountP
section
theorem countP_drop_le {α : Type} (l : List α) (f : α → Bool) (P : α → Prop) [DecidablePred P] :
    l.countP (fun c => if P c then false else f c) ≤ l.countP f := by
  apply List.countP_mono_left
  intro x _ h
  by_cases hP : P x <;> simp_all

theorem countP_drop_lt {α : Type} (l : List α) (f : α → Bool) (P : α → Prop) [DecidablePred P]
    (a : α) (ha : a ∈ l) (hPa : P a) (hfa : f a = true) :
    l.countP (fun c => if P c then false else f c) < l.countP f := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons]
    have hle := countP_drop_le xs f P
    by_cases hx : x = a
    · subst hx
      have h1 : (if (if P x then false else f x) = true then 1 else 0) = 0 := by simp [hPa]
      have h2 : (if f x = true then 1 else 0) = 1 := by simp [hfa]
      rw [h1, h2]
      omega
    · have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h.symm hx
        · exact h
      have h2 := ih ha'
      have h3 : (if (if P x then false else f x) = true then 1 else 0) ≤ (if f x = true then 1 else 0) := by
        by_cases hPx : P x <;> by_cases hfx : f x = true <;> simp [hPx, hfx]
      omega

/-- `countP_drop_lt` with the counted predicate written as a lambda, as unveiled goals show it. -/
theorem countP_drop_lt' {α : Type} (l : List α) (f : α → Bool) (P : α → Prop) [DecidablePred P]
    (a : α) (ha : a ∈ l) (hPa : P a) (hfa : f a = true) :
    l.countP (fun c => if P c then false else f c) < l.countP (fun c => f c) :=
  countP_drop_lt l f P a ha hPa hfa

theorem countP_drop_eq {α : Type} (l : List α) (f : α → Bool) (P : α → Prop) [DecidablePred P]
    (h : ∀ c, ¬ P c) : l.countP (fun c => if P c then false else f c) = l.countP f := by
  congr 1
  funext c
  simp [h c]
end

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

-- The model's safety clause NoError (`error = false`) follows in one state from TlbNoError.
derive [NoError] from [TlbNoError]
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- lemma module Ranks
section
/-- The pcs of an initiator's ForSend loop. -/
def isFS {pcLabel : Type} [pcLabel_EnumClass pcLabel] (x : pcLabel) : Prop :=
  x = pcLabel_EnumClass.InitiatorForSend ∨ x = pcLabel_EnumClass.InitiatorCheckCpuPmap ∨
  x = pcLabel_EnumClass.InitiatorLockAction ∨ x = pcLabel_EnumClass.InitiatorSetActionNeeded ∨
  x = pcLabel_EnumClass.InitiatorUnlockAction ∨ x = pcLabel_EnumClass.InitiatorInterrupt

/-- The pcs at which a responder holds its own action lock. -/
def isResp {pcLabel : Type} [pcLabel_EnumClass pcLabel] (x : pcLabel) : Prop :=
  x = pcLabel_EnumClass.ResponderRefreshTlb ∨ x = pcLabel_EnumClass.ResponderClearActionNeeded ∨
  x = pcLabel_EnumClass.ResponderUnlockAction

/-- The pcs at which an initiator holds the lock of its `writepmap`. -/
def isLP {pcLabel : Type} [pcLabel_EnumClass pcLabel] (x : pcLabel) : Prop :=
  isFS x ∨ x = pcLabel_EnumClass.InitiatorWaitForQuiescence ∨ x = pcLabel_EnumClass.InitiatorUpdateEntry ∨
  x = pcLabel_EnumClass.InitiatorMaybeRefreshOwnTlb ∨ x = pcLabel_EnumClass.InitiatorUnlockPmap

/-- Position of an initiator in its ForSend loop (`x` its pc, `y` the pc of its current cpu).
Each step of the initiator lowers `9 * |todo| + fsOff`; at `InitiatorLockAction` the current
cpu's responder releases its action lock in three steps. -/
def fsOff {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] (x y : pcLabel) : Nat :=
  if x = pcLabel_EnumClass.InitiatorCheckCpuPmap then 8
  else if x = pcLabel_EnumClass.InitiatorLockAction then
    (if y = pcLabel_EnumClass.ResponderRefreshTlb then 7
     else if y = pcLabel_EnumClass.ResponderClearActionNeeded then 6
     else if y = pcLabel_EnumClass.ResponderUnlockAction then 5
     else 4)
  else if x = pcLabel_EnumClass.InitiatorSetActionNeeded then 3
  else if x = pcLabel_EnumClass.InitiatorUnlockAction then 2
  else if x = pcLabel_EnumClass.InitiatorInterrupt then 1
  else 0

/-- Steps a processor that must answer a shootdown of its own pmap still takes before it is
stuck, inactive, at `ResponderLockAction`. -/
def actRank {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] (x : pcLabel) : Nat :=
  if x = pcLabel_EnumClass.MainCheck then 7
  else if x = pcLabel_EnumClass.MainChoose then 6
  else if x = pcLabel_EnumClass.InitiatorDeactivate then 5
  else if x = pcLabel_EnumClass.MainHandleInterrupt then 3
  else if x = pcLabel_EnumClass.ResponderReactivate then 3
  else if x = pcLabel_EnumClass.ResponderCheck then 2
  else if x = pcLabel_EnumClass.ResponderDeactivate then 1
  else if x = pcLabel_EnumClass.ResponderLockAction then 0
  else 4

/-- Distance of a processor's pc from `MainCheck` or `ResponderClearActionNeeded`. -/
def mainRank {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] (x : pcLabel) : Nat :=
  if x = pcLabel_EnumClass.MainCheck then 0
  else if x = pcLabel_EnumClass.ResponderClearActionNeeded then 0
  else if x = pcLabel_EnumClass.ResponderRefreshTlb then 1
  else if x = pcLabel_EnumClass.ResponderLockAction then 2
  else if x = pcLabel_EnumClass.ResponderDeactivate then 3
  else if x = pcLabel_EnumClass.ResponderCheck then 4
  else if x = pcLabel_EnumClass.MainHandleInterrupt then 5
  else if x = pcLabel_EnumClass.ResponderReactivate then 5
  else if x = pcLabel_EnumClass.ResponderUnlockAction then 6
  else if x = pcLabel_EnumClass.InitiatorReactivate then 6
  else if x = pcLabel_EnumClass.InitiatorUnlockPmap then 7
  else if x = pcLabel_EnumClass.InitiatorMaybeRefreshOwnTlb then 8
  else if x = pcLabel_EnumClass.InitiatorUpdateEntry then 9
  else if x = pcLabel_EnumClass.InitiatorWaitForQuiescence then 10
  else if x = pcLabel_EnumClass.InitiatorLockPmap then 12
  else if x = pcLabel_EnumClass.InitiatorDeactivate then 13
  else if x = pcLabel_EnumClass.MainChoose then 14
  else if x = pcLabel_EnumClass.Boot then 15
  else 11

theorem fsOff_fs {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] (y : pcLabel) :
    fsOff pcLabel_EnumClass.InitiatorForSend y = 0 := by grind [fsOff]
theorem fsOff_cc {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] (y : pcLabel) :
    fsOff pcLabel_EnumClass.InitiatorCheckCpuPmap y = 8 := by grind [fsOff]
theorem fsOff_sa {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] (y : pcLabel) :
    fsOff pcLabel_EnumClass.InitiatorSetActionNeeded y = 3 := by grind [fsOff]
theorem fsOff_ua {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] (y : pcLabel) :
    fsOff pcLabel_EnumClass.InitiatorUnlockAction y = 2 := by grind [fsOff]
theorem fsOff_ic {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] (y : pcLabel) :
    fsOff pcLabel_EnumClass.InitiatorInterrupt y = 1 := by grind [fsOff]
theorem fsOff_la_rr {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] :
    fsOff (pcLabel_EnumClass.InitiatorLockAction : pcLabel) pcLabel_EnumClass.ResponderRefreshTlb = 7 := by grind [fsOff]
theorem fsOff_la_rc {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] :
    fsOff (pcLabel_EnumClass.InitiatorLockAction : pcLabel) pcLabel_EnumClass.ResponderClearActionNeeded = 6 := by grind [fsOff]
theorem fsOff_la_ru {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] :
    fsOff (pcLabel_EnumClass.InitiatorLockAction : pcLabel) pcLabel_EnumClass.ResponderUnlockAction = 5 := by grind [fsOff]
theorem fsOff_la_nr {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] (y : pcLabel)
    (h : ¬ isResp y) : fsOff pcLabel_EnumClass.InitiatorLockAction y = 4 := by grind [fsOff, isResp]
theorem fsOff_la_le {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] (y : pcLabel) :
    4 ≤ fsOff pcLabel_EnumClass.InitiatorLockAction y ∧ fsOff pcLabel_EnumClass.InitiatorLockAction y ≤ 7 := by
  grind [fsOff]

theorem actRank_Boot {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.Boot : pcLabel) = 4 := by grind (splits := 40) [actRank]
theorem actRank_MainCheck {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.MainCheck : pcLabel) = 7 := by grind (splits := 40) [actRank]
theorem actRank_MainChoose {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.MainChoose : pcLabel) = 6 := by grind (splits := 40) [actRank]
theorem actRank_MainHandleInterrupt {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.MainHandleInterrupt : pcLabel) = 3 := by grind (splits := 40) [actRank]
theorem actRank_InitiatorDeactivate {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.InitiatorDeactivate : pcLabel) = 5 := by grind (splits := 40) [actRank]
theorem actRank_InitiatorLockPmap {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.InitiatorLockPmap : pcLabel) = 4 := by grind (splits := 40) [actRank]
theorem actRank_InitiatorForSend {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.InitiatorForSend : pcLabel) = 4 := by grind (splits := 40) [actRank]
theorem actRank_InitiatorCheckCpuPmap {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.InitiatorCheckCpuPmap : pcLabel) = 4 := by grind (splits := 40) [actRank]
theorem actRank_InitiatorLockAction {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.InitiatorLockAction : pcLabel) = 4 := by grind (splits := 40) [actRank]
theorem actRank_InitiatorSetActionNeeded {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.InitiatorSetActionNeeded : pcLabel) = 4 := by grind (splits := 40) [actRank]
theorem actRank_InitiatorUnlockAction {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.InitiatorUnlockAction : pcLabel) = 4 := by grind (splits := 40) [actRank]
theorem actRank_InitiatorInterrupt {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.InitiatorInterrupt : pcLabel) = 4 := by grind (splits := 40) [actRank]
theorem actRank_InitiatorWaitForQuiescence {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.InitiatorWaitForQuiescence : pcLabel) = 4 := by grind (splits := 40) [actRank]
theorem actRank_InitiatorUpdateEntry {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.InitiatorUpdateEntry : pcLabel) = 4 := by grind (splits := 40) [actRank]
theorem actRank_InitiatorMaybeRefreshOwnTlb {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.InitiatorMaybeRefreshOwnTlb : pcLabel) = 4 := by grind (splits := 40) [actRank]
theorem actRank_InitiatorUnlockPmap {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.InitiatorUnlockPmap : pcLabel) = 4 := by grind (splits := 40) [actRank]
theorem actRank_InitiatorReactivate {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.InitiatorReactivate : pcLabel) = 4 := by grind (splits := 40) [actRank]
theorem actRank_ResponderCheck {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.ResponderCheck : pcLabel) = 2 := by grind (splits := 40) [actRank]
theorem actRank_ResponderDeactivate {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.ResponderDeactivate : pcLabel) = 1 := by grind (splits := 40) [actRank]
theorem actRank_ResponderLockAction {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.ResponderLockAction : pcLabel) = 0 := by grind (splits := 40) [actRank]
theorem actRank_ResponderRefreshTlb {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.ResponderRefreshTlb : pcLabel) = 4 := by grind (splits := 40) [actRank]
theorem actRank_ResponderClearActionNeeded {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.ResponderClearActionNeeded : pcLabel) = 4 := by grind (splits := 40) [actRank]
theorem actRank_ResponderUnlockAction {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.ResponderUnlockAction : pcLabel) = 4 := by grind (splits := 40) [actRank]
theorem actRank_ResponderReactivate {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : actRank (pcLabel_EnumClass.ResponderReactivate : pcLabel) = 3 := by grind (splits := 40) [actRank]
theorem mainRank_Boot {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.Boot : pcLabel) = 15 := by grind (splits := 40) [mainRank]
theorem mainRank_MainCheck {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.MainCheck : pcLabel) = 0 := by grind (splits := 40) [mainRank]
theorem mainRank_MainChoose {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.MainChoose : pcLabel) = 14 := by grind (splits := 40) [mainRank]
theorem mainRank_MainHandleInterrupt {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.MainHandleInterrupt : pcLabel) = 5 := by grind (splits := 40) [mainRank]
theorem mainRank_InitiatorDeactivate {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.InitiatorDeactivate : pcLabel) = 13 := by grind (splits := 40) [mainRank]
theorem mainRank_InitiatorLockPmap {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.InitiatorLockPmap : pcLabel) = 12 := by grind (splits := 40) [mainRank]
theorem mainRank_InitiatorForSend {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.InitiatorForSend : pcLabel) = 11 := by grind (splits := 40) [mainRank]
theorem mainRank_InitiatorCheckCpuPmap {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.InitiatorCheckCpuPmap : pcLabel) = 11 := by grind (splits := 40) [mainRank]
theorem mainRank_InitiatorLockAction {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.InitiatorLockAction : pcLabel) = 11 := by grind (splits := 40) [mainRank]
theorem mainRank_InitiatorSetActionNeeded {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.InitiatorSetActionNeeded : pcLabel) = 11 := by grind (splits := 40) [mainRank]
theorem mainRank_InitiatorUnlockAction {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.InitiatorUnlockAction : pcLabel) = 11 := by grind (splits := 40) [mainRank]
theorem mainRank_InitiatorInterrupt {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.InitiatorInterrupt : pcLabel) = 11 := by grind (splits := 40) [mainRank]
theorem mainRank_InitiatorWaitForQuiescence {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.InitiatorWaitForQuiescence : pcLabel) = 10 := by grind (splits := 40) [mainRank]
theorem mainRank_InitiatorUpdateEntry {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.InitiatorUpdateEntry : pcLabel) = 9 := by grind (splits := 40) [mainRank]
theorem mainRank_InitiatorMaybeRefreshOwnTlb {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.InitiatorMaybeRefreshOwnTlb : pcLabel) = 8 := by grind (splits := 40) [mainRank]
theorem mainRank_InitiatorUnlockPmap {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.InitiatorUnlockPmap : pcLabel) = 7 := by grind (splits := 40) [mainRank]
theorem mainRank_InitiatorReactivate {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.InitiatorReactivate : pcLabel) = 6 := by grind (splits := 40) [mainRank]
theorem mainRank_ResponderCheck {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.ResponderCheck : pcLabel) = 4 := by grind (splits := 40) [mainRank]
theorem mainRank_ResponderDeactivate {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.ResponderDeactivate : pcLabel) = 3 := by grind (splits := 40) [mainRank]
theorem mainRank_ResponderLockAction {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.ResponderLockAction : pcLabel) = 2 := by grind (splits := 40) [mainRank]
theorem mainRank_ResponderRefreshTlb {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.ResponderRefreshTlb : pcLabel) = 1 := by grind (splits := 40) [mainRank]
theorem mainRank_ResponderClearActionNeeded {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.ResponderClearActionNeeded : pcLabel) = 0 := by grind (splits := 40) [mainRank]
theorem mainRank_ResponderUnlockAction {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.ResponderUnlockAction : pcLabel) = 6 := by grind (splits := 40) [mainRank]
theorem mainRank_ResponderReactivate {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : mainRank (pcLabel_EnumClass.ResponderReactivate : pcLabel) = 5 := by grind (splits := 40) [mainRank]
end

-- lemma module FsA_next
section
veil_temporal_lemma fsA_next (q : processor) (m : pmap) (l : List processor) (r : Nat) :
    (□ ⌜ ∀ q : processor, (pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) → userpmap (currentcpu q) = writepmap q ⌝ ∧ □ ⌜ ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m ⌝) |-tl-
    (⌜ isFS (pc q) ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ 9 * List.countP (fun c => todo q c) l + fsOff (pc q) (pc (currentcpu q)) = r ∧ ¬ (pc q = InitiatorLockAction ∧ isResp (pc (currentcpu q))) ⌝ ∧ ⟨ NextStep ⟩ ⇒ ◯ (⌜ isFS (pc q) ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ 9 * List.countP (fun c => todo q c) l + fsOff (pc q) (pc (currentcpu q)) = r ∧ ¬ (pc q = InitiatorLockAction ∧ isResp (pc (currentcpu q))) ⌝ ∨ ⌜ (pc q = InitiatorWaitForQuiescence ∧ writepmap q = m) ∨ (isFS (pc q) ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ 9 * List.countP (fun c => todo q c) l + fsOff (pc q) (pc (currentcpu q)) < r) ⌝)) := by
  tstart h_TlbMatchInv h_TlbPLInv
  tmonotone
  unveil_temporal_wp
  case BootProcessor =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case MainCheckTlb =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case ChooseInitiator =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case SkipInitiator =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case HandleInterrupt =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case BeginShootdown =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case AcquirePmapLock =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case SelectShootdownCpu =>
    intro hg1 hg2
    by_cases hq : p = q
    · subst hq
      have hlt := countP_drop_lt' l _ (fun c => p = p ∧ cpu = c) cpu (h.2.2.1 cpu hg2) ⟨rfl, rfl⟩ hg2
      beta_reduce at hlt
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case ExitShootdownCpuLoop =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case CheckCpuPmap =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case AcquireActionLockForCpu =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case SetActionNeeded =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case UnlockActionForCpu =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case InterruptCpu =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case WaitForCpuQuiescence =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case ExitQuiescenceLoop =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case UpdatePageEntry =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case MaybeRefreshOwnTlb =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case UnlockPmap =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case ReactivateInitiator =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case CheckActionNeeded =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case DeactivateResponder =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case AcquireResponderActionLock =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case RefreshTlbFromPmap =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case ClearActionNeeded =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case UnlockResponderAction =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case ReactivateResponder =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
end

-- lemma module FsA_leads
section
veil_temporal_lemma fsA_leads (q : processor) (m : pmap) (l : List processor) (r : Nat) :
    (□ ⟨ NextStep ⟩ ∧ 𝒲ℱ (BootProcessor q · ∨ MainCheckTlb q ∨ ChooseInitiator q ∨ SkipInitiator q ∨ HandleInterrupt q ∨ BeginShootdown q · ∨ AcquirePmapLock q ∨ SelectShootdownCpu q · ∨ ExitShootdownCpuLoop q ∨ CheckCpuPmap q ∨ AcquireActionLockForCpu q ∨ SetActionNeeded q ∨ UnlockActionForCpu q ∨ InterruptCpu q ∨ WaitForCpuQuiescence q · ∨ ExitQuiescenceLoop q ∨ UpdatePageEntry q · ∨ MaybeRefreshOwnTlb q ∨ UnlockPmap q ∨ ReactivateInitiator q ∨ CheckActionNeeded q ∨ DeactivateResponder q ∨ AcquireResponderActionLock q ∨ RefreshTlbFromPmap q ∨ ClearActionNeeded q ∨ UnlockResponderAction q ∨ ReactivateResponder q) ∧ □ ⌜ ∀ q : processor, (pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) → userpmap (currentcpu q) = writepmap q ⌝ ∧ □ ⌜ ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m ⌝ ∧ □ ⌜ ∀ c : processor, actionlock c ↔ ((pc c = ResponderRefreshTlb ∨ pc c = ResponderClearActionNeeded ∨ pc c = ResponderUnlockAction) ∨ ∃ q : processor, (pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction) ∧ currentcpu q = c) ⌝ ∧ □ ⌜ ∀ p q : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) → (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt ∨ pc q = InitiatorWaitForQuiescence ∨ pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb ∨ pc q = InitiatorUnlockPmap) → writepmap p = writepmap q → p = q ⌝) |-tl-
    (⌜ isFS (pc q) ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ 9 * List.countP (fun c => todo q c) l + fsOff (pc q) (pc (currentcpu q)) = r ∧ ¬ (pc q = InitiatorLockAction ∧ isResp (pc (currentcpu q))) ⌝ ↝ ⌜ (pc q = InitiatorWaitForQuiescence ∧ writepmap q = m) ∨ (isFS (pc q) ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ 9 * List.countP (fun c => todo q c) l + fsOff (pc q) (pc (currentcpu q)) < r) ⌝) := by
  tstart hNext hW h_TlbMatchInv h_TlbPLInv h_TlbALInv h_TlbPLUniq
  thave_veil_temporal_lemma h1 := fsA_next q m l r ⟨h_TlbMatchInv, h_TlbPLInv⟩
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  · tassumption
  · tclear * -
    tmonotone
    unveil_temporal_wp
    on_goal 8 =>
      intro hg1 hg2
      have hlt := countP_drop_lt' l _ (fun c => w = c) w (h.2.2.1 w hg2) rfl hg2
      beta_reduce at hlt
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    all_goals
      intros
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  · tclear * - h_TlbMatchInv h_TlbALInv h_TlbPLUniq
    tmonotone
    unveil_temporal
    grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
end

-- lemma module FsB_next
section
set_option maxHeartbeats 8000000 in
veil_temporal_lemma fsB_next (q : processor) (m : pmap) (l : List processor) (r : Nat) (c : processor) :
    (□ ⌜ ∀ c : processor, actionlock c ↔ ((pc c = ResponderRefreshTlb ∨ pc c = ResponderClearActionNeeded ∨ pc c = ResponderUnlockAction) ∨ ∃ q : processor, (pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction) ∧ currentcpu q = c) ⌝) |-tl-
    (⌜ isFS (pc q) ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ 9 * List.countP (fun c => todo q c) l + fsOff (pc q) (pc (currentcpu q)) = r ∧ pc q = InitiatorLockAction ∧ currentcpu q = c ∧ isResp (pc c) ⌝ ∧ ⟨ NextStep ⟩ ⇒ ◯ (⌜ isFS (pc q) ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ 9 * List.countP (fun c => todo q c) l + fsOff (pc q) (pc (currentcpu q)) = r ∧ pc q = InitiatorLockAction ∧ currentcpu q = c ∧ isResp (pc c) ⌝ ∨ ⌜ (pc q = InitiatorWaitForQuiescence ∧ writepmap q = m) ∨ (isFS (pc q) ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ 9 * List.countP (fun c => todo q c) l + fsOff (pc q) (pc (currentcpu q)) < r) ⌝)) := by
  tstart h_TlbALInv
  tmonotone
  unveil_temporal_wp
  case BootProcessor =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case MainCheckTlb =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case ChooseInitiator =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case SkipInitiator =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case HandleInterrupt =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case BeginShootdown =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case AcquirePmapLock =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case SelectShootdownCpu =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case ExitShootdownCpuLoop =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case CheckCpuPmap =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case AcquireActionLockForCpu =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case SetActionNeeded =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case UnlockActionForCpu =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case InterruptCpu =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case WaitForCpuQuiescence =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case ExitQuiescenceLoop =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case UpdatePageEntry =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case MaybeRefreshOwnTlb =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case UnlockPmap =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case ReactivateInitiator =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case CheckActionNeeded =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case DeactivateResponder =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case AcquireResponderActionLock =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case RefreshTlbFromPmap =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case ClearActionNeeded =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case UnlockResponderAction =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  case ReactivateResponder =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
end

-- lemma module FsB_leads
section
set_option maxHeartbeats 8000000 in
veil_temporal_lemma fsB_leads (q : processor) (m : pmap) (l : List processor) (r : Nat) (c : processor) :
    (□ ⟨ NextStep ⟩ ∧ 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c ∨ ReactivateResponder c) ∧ □ ⌜ ∀ c : processor, actionlock c ↔ ((pc c = ResponderRefreshTlb ∨ pc c = ResponderClearActionNeeded ∨ pc c = ResponderUnlockAction) ∨ ∃ q : processor, (pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction) ∧ currentcpu q = c) ⌝) |-tl-
    (⌜ isFS (pc q) ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ 9 * List.countP (fun c => todo q c) l + fsOff (pc q) (pc (currentcpu q)) = r ∧ pc q = InitiatorLockAction ∧ currentcpu q = c ∧ isResp (pc c) ⌝ ↝ ⌜ (pc q = InitiatorWaitForQuiescence ∧ writepmap q = m) ∨ (isFS (pc q) ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ 9 * List.countP (fun c => todo q c) l + fsOff (pc q) (pc (currentcpu q)) < r) ⌝) := by
  tstart hNext hW h_TlbALInv
  thave_veil_temporal_lemma h1 := fsB_next q m l r c h_TlbALInv
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  · tassumption
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals
      intros
      (try split_ifs) <;> grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
  · tclear * -
    tmonotone
    unveil_temporal
    grind [isFS, isResp, isLP, fsOff_fs, fsOff_cc, fsOff_sa, fsOff_ua, fsOff_ic, fsOff_la_rr, fsOff_la_rc, fsOff_la_ru, fsOff_la_nr, fsOff_la_le]
end

-- lemma module FsLoop
section
set_option maxHeartbeats 8000000 in
veil_temporal_lemma fsLoop (q : processor) (m : pmap) (l : List processor) :
    (□ ⟨ NextStep ⟩ ∧ (∀ c : processor, 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c ∨ ReactivateResponder c)) ∧ □ ⌜ ∀ q : processor, (pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) → userpmap (currentcpu q) = writepmap q ⌝ ∧ □ ⌜ ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m ⌝ ∧ □ ⌜ ∀ c : processor, actionlock c ↔ ((pc c = ResponderRefreshTlb ∨ pc c = ResponderClearActionNeeded ∨ pc c = ResponderUnlockAction) ∨ ∃ q : processor, (pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction) ∧ currentcpu q = c) ⌝ ∧ □ ⌜ ∀ p q : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) → (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt ∨ pc q = InitiatorWaitForQuiescence ∨ pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb ∨ pc q = InitiatorUnlockPmap) → writepmap p = writepmap q → p = q ⌝) |-tl-
    (⌜ isFS (pc q) ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ⌝ ↝ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝) := by
  tstart hNext hWF h_TlbMatchInv h_TlbPLInv h_TlbALInv h_TlbPLUniq
  thave hLat : ∀ (r : Nat), ⌜ isFS (pc q) ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ 9 * List.countP (fun c => todo q c) l + fsOff (pc q) (pc (currentcpu q)) = r ⌝ ↝ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ by
    tapply Lentil.leads_to_lattice (show WellFounded (· < ·) from Nat.lt_wfRel.wf)
    tintro r
    thave hConv : ⌜ (pc q = InitiatorWaitForQuiescence ∧ writepmap q = m) ∨ (isFS (pc q) ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ 9 * List.countP (fun c => todo q c) l + fsOff (pc q) (pc (currentcpu q)) < r) ⌝ ⇒ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ∨ ∃ d, ⌞ d < r ⌟ ∧ ⌜ isFS (pc q) ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ 9 * List.countP (fun c => todo q c) l + fsOff (pc q) (pc (currentcpu q)) = d ⌝) by
      tclear * -
      tmonotone
      unveil_temporal
      rcases h with h | ⟨h1, h2, h3, h4⟩
      · exact Or.inl h
      · exact Or.inr ⟨_, h4, h1, h2, h3, rfl⟩
    tapply Lentil.leads_to_conseq_rhs hConv
    tclear hConv
    thave hSplit : ⌜ isFS (pc q) ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ 9 * List.countP (fun c => todo q c) l + fsOff (pc q) (pc (currentcpu q)) = r ⌝ ⇒ (⌜ isFS (pc q) ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ 9 * List.countP (fun c => todo q c) l + fsOff (pc q) (pc (currentcpu q)) = r ∧ ¬ (pc q = InitiatorLockAction ∧ isResp (pc (currentcpu q))) ⌝ ∨ ∃ c, ⌜ isFS (pc q) ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ 9 * List.countP (fun c => todo q c) l + fsOff (pc q) (pc (currentcpu q)) = r ∧ pc q = InitiatorLockAction ∧ currentcpu q = c ∧ isResp (pc c) ⌝) by
      tclear * -
      tmonotone
      unveil_temporal
      grind
    tapply Lentil.leads_to_conseq_lhs hSplit
    tclear hSplit
    tapply Lentil.leads_to_or_lhs'
    tsplit_ands
    · thave hW := hWF q
      thave_veil_temporal_lemma h := fsA_leads q m l r ⟨hNext, hW, h_TlbMatchInv, h_TlbPLInv, h_TlbALInv, h_TlbPLUniq⟩
      tassumption
    · tapply Lentil.leads_to_exists_lhs'
      tintro c
      thave hW := hWF c
      thave_veil_temporal_lemma h := fsB_leads q m l r c ⟨hNext, hW, h_TlbALInv⟩
      tassumption
  thave hCover : ⌜ isFS (pc q) ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ⌝ ⇒ ∃ (r : Nat), ⌜ isFS (pc q) ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ 9 * List.countP (fun c => todo q c) l + fsOff (pc q) (pc (currentcpu q)) = r ⌝ by
    tclear * -
    tmonotone
    unveil_temporal
    exact ⟨_, h.1, h.2.1, h.2.2, rfl⟩
  tapply Lentil.leads_to_conseq_lhs hCover
  tapply Lentil.leads_to_exists_lhs' hLat
end

-- lemma module WfqE_next
section
set_option maxHeartbeats 8000000 in
veil_temporal_lemma wfqE_next (q : processor) (m : pmap) (l : List processor) (N : Nat) :
    (□ ⌜ ∀ q c : processor, todo q c → pc c ≠ Boot ⌝) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ ∀ c, ¬ todo q c ⌝ ∧ ⟨ NextStep ⟩ ⇒ ◯ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ ∀ c, ¬ todo q c ⌝ ∨ ⌜ (pc q = InitiatorUpdateEntry ∧ writepmap q = m) ∨ (pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l < N) ⌝)) := by
  tstart h_TlbTodoInv
  tmonotone
  unveil_temporal_wp
  case BootProcessor =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case MainCheckTlb =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case ChooseInitiator =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case SkipInitiator =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case HandleInterrupt =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case BeginShootdown =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case AcquirePmapLock =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case SelectShootdownCpu =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case ExitShootdownCpuLoop =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case CheckCpuPmap =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case AcquireActionLockForCpu =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case SetActionNeeded =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case UnlockActionForCpu =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case InterruptCpu =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case WaitForCpuQuiescence =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case ExitQuiescenceLoop =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case UpdatePageEntry =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case MaybeRefreshOwnTlb =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case UnlockPmap =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case ReactivateInitiator =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case CheckActionNeeded =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case DeactivateResponder =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case AcquireResponderActionLock =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case RefreshTlbFromPmap =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case ClearActionNeeded =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case UnlockResponderAction =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case ReactivateResponder =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
end

-- lemma module WfqI_next
section
set_option maxHeartbeats 8000000 in
veil_temporal_lemma wfqI_next (q : processor) (m : pmap) (l : List processor) (N : Nat) (c : processor) (k : Nat) :
    (□ ⌜ ∀ q c : processor, todo q c → pc c ≠ Boot ⌝ ∧ □ ⌜ ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → actionneeded p ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → (interrupt p ∨ (pc p = ResponderCheck ∨ pc p = ResponderDeactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderReactivate)) ⌝) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ todo q c ∧ (if userpmap c = writepmap q ∧ c ≠ q then actRank (pc c) else 0) = k ∧ (¬ active c ∨ userpmap c ≠ writepmap q ∨ c = q) ⌝ ∧ ⟨ NextStep ⟩ ⇒ ◯ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ todo q c ∧ (if userpmap c = writepmap q ∧ c ≠ q then actRank (pc c) else 0) = k ∧ (¬ active c ∨ userpmap c ≠ writepmap q ∨ c = q) ⌝ ∨ ⌜ (pc q = InitiatorUpdateEntry ∧ writepmap q = m) ∨ (pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l < N) ∨ (pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ todo q c ∧ (if userpmap c = writepmap q ∧ c ≠ q then actRank (pc c) else 0) < k) ⌝)) := by
  tstart h_TlbTodoInv h_TlbPLInv h_TlbPh2Inv_proc_needed h_TlbPh2Inv_proc_waiting
  tmonotone
  unveil_temporal_wp
  case BootProcessor =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case MainCheckTlb =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case ChooseInitiator =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case SkipInitiator =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case HandleInterrupt =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case BeginShootdown =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case AcquirePmapLock =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case SelectShootdownCpu =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case ExitShootdownCpuLoop =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case CheckCpuPmap =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case AcquireActionLockForCpu =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case SetActionNeeded =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case UnlockActionForCpu =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case InterruptCpu =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case WaitForCpuQuiescence =>
    intro hg1 hg2 hg3
    by_cases hq : p = q
    · subst hq
      have hlt := countP_drop_lt' l _ (fun c => p = p ∧ cpu = c) cpu (h.2.2.1 cpu hg2) ⟨rfl, rfl⟩ hg2
      beta_reduce at hlt
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case ExitQuiescenceLoop =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case UpdatePageEntry =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case MaybeRefreshOwnTlb =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case UnlockPmap =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case ReactivateInitiator =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case CheckActionNeeded =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case DeactivateResponder =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case AcquireResponderActionLock =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case RefreshTlbFromPmap =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case ClearActionNeeded =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case UnlockResponderAction =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case ReactivateResponder =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
end

-- lemma module WfqA_next
section
set_option maxHeartbeats 8000000 in
veil_temporal_lemma wfqA_next (q : processor) (m : pmap) (l : List processor) (N : Nat) (c : processor) (k : Nat) :
    (□ ⌜ ∀ q c : processor, todo q c → pc c ≠ Boot ⌝ ∧ □ ⌜ ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → actionneeded p ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → (interrupt p ∨ (pc p = ResponderCheck ∨ pc p = ResponderDeactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderReactivate)) ⌝) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ todo q c ∧ (if userpmap c = writepmap q ∧ c ≠ q then actRank (pc c) else 0) = k ∧ active c ∧ userpmap c = writepmap q ∧ c ≠ q ⌝ ∧ ⟨ NextStep ⟩ ⇒ ◯ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ todo q c ∧ (if userpmap c = writepmap q ∧ c ≠ q then actRank (pc c) else 0) = k ∧ active c ∧ userpmap c = writepmap q ∧ c ≠ q ⌝ ∨ ⌜ (pc q = InitiatorUpdateEntry ∧ writepmap q = m) ∨ (pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l < N) ∨ (pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ todo q c ∧ (if userpmap c = writepmap q ∧ c ≠ q then actRank (pc c) else 0) < k) ⌝)) := by
  tstart h_TlbTodoInv h_TlbPLInv h_TlbPh2Inv_proc_needed h_TlbPh2Inv_proc_waiting
  tmonotone
  unveil_temporal_wp
  case BootProcessor =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case MainCheckTlb =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case ChooseInitiator =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case SkipInitiator =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case HandleInterrupt =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case BeginShootdown =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case AcquirePmapLock =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case SelectShootdownCpu =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case ExitShootdownCpuLoop =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case CheckCpuPmap =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case AcquireActionLockForCpu =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case SetActionNeeded =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case UnlockActionForCpu =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case InterruptCpu =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case WaitForCpuQuiescence =>
    intro hg1 hg2 hg3
    by_cases hq : p = q
    · subst hq
      have hlt := countP_drop_lt' l _ (fun c => p = p ∧ cpu = c) cpu (h.2.2.1 cpu hg2) ⟨rfl, rfl⟩ hg2
      beta_reduce at hlt
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case ExitQuiescenceLoop =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case UpdatePageEntry =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case MaybeRefreshOwnTlb =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case UnlockPmap =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case ReactivateInitiator =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case CheckActionNeeded =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case DeactivateResponder =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case AcquireResponderActionLock =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case RefreshTlbFromPmap =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case ClearActionNeeded =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case UnlockResponderAction =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  case ReactivateResponder =>
    intros
    by_cases hq : p = q
    · subst hq
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
      by_cases hc : p = c
      · subst hc
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hc, Ne.symm hc, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
end

-- lemma module WfqE_leads
section
set_option maxHeartbeats 8000000 in
veil_temporal_lemma wfqE_leads (q : processor) (m : pmap) (l : List processor) (N : Nat) :
    (□ ⟨ NextStep ⟩ ∧ 𝒲ℱ (BootProcessor q · ∨ MainCheckTlb q ∨ ChooseInitiator q ∨ SkipInitiator q ∨ HandleInterrupt q ∨ BeginShootdown q · ∨ AcquirePmapLock q ∨ SelectShootdownCpu q · ∨ ExitShootdownCpuLoop q ∨ CheckCpuPmap q ∨ AcquireActionLockForCpu q ∨ SetActionNeeded q ∨ UnlockActionForCpu q ∨ InterruptCpu q ∨ WaitForCpuQuiescence q · ∨ ExitQuiescenceLoop q ∨ UpdatePageEntry q · ∨ MaybeRefreshOwnTlb q ∨ UnlockPmap q ∨ ReactivateInitiator q ∨ CheckActionNeeded q ∨ DeactivateResponder q ∨ AcquireResponderActionLock q ∨ RefreshTlbFromPmap q ∨ ClearActionNeeded q ∨ UnlockResponderAction q ∨ ReactivateResponder q) ∧ □ ⌜ ∀ q c : processor, todo q c → pc c ≠ Boot ⌝) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ ∀ c, ¬ todo q c ⌝ ↝ ⌜ (pc q = InitiatorUpdateEntry ∧ writepmap q = m) ∨ (pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l < N) ⌝) := by
  tstart hNext hW h_TlbTodoInv
  thave_veil_temporal_lemma h1 := wfqE_next q m l N h_TlbTodoInv
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  · tassumption
  · tclear * -
    tmonotone
    unveil_temporal_wp
    on_goal 15 =>
      intro hg1 hg2 hg3
      have hlt := countP_drop_lt' l _ (fun c => w = c) w (h.2.2.1 w hg2) rfl hg2
      beta_reduce at hlt
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    all_goals
      intros
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  · tclear * -
    tmonotone
    unveil_temporal
    grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
end

-- lemma module WfqI_leads
section
set_option maxHeartbeats 8000000 in
veil_temporal_lemma wfqI_leads (q : processor) (m : pmap) (l : List processor) (N : Nat) (c : processor) (k : Nat) :
    (□ ⟨ NextStep ⟩ ∧ 𝒲ℱ (BootProcessor q · ∨ MainCheckTlb q ∨ ChooseInitiator q ∨ SkipInitiator q ∨ HandleInterrupt q ∨ BeginShootdown q · ∨ AcquirePmapLock q ∨ SelectShootdownCpu q · ∨ ExitShootdownCpuLoop q ∨ CheckCpuPmap q ∨ AcquireActionLockForCpu q ∨ SetActionNeeded q ∨ UnlockActionForCpu q ∨ InterruptCpu q ∨ WaitForCpuQuiescence q · ∨ ExitQuiescenceLoop q ∨ UpdatePageEntry q · ∨ MaybeRefreshOwnTlb q ∨ UnlockPmap q ∨ ReactivateInitiator q ∨ CheckActionNeeded q ∨ DeactivateResponder q ∨ AcquireResponderActionLock q ∨ RefreshTlbFromPmap q ∨ ClearActionNeeded q ∨ UnlockResponderAction q ∨ ReactivateResponder q) ∧ □ ⌜ ∀ q c : processor, todo q c → pc c ≠ Boot ⌝ ∧ □ ⌜ ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → actionneeded p ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → (interrupt p ∨ (pc p = ResponderCheck ∨ pc p = ResponderDeactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderReactivate)) ⌝ ∧ □ ⌜ ∀ p : processor, active p ↔ ¬ (pc p = InitiatorLockPmap ∨ pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap ∨ pc p = InitiatorReactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction ∨ pc p = ResponderReactivate) ⌝) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ todo q c ∧ (if userpmap c = writepmap q ∧ c ≠ q then actRank (pc c) else 0) = k ∧ (¬ active c ∨ userpmap c ≠ writepmap q ∨ c = q) ⌝ ↝ ⌜ (pc q = InitiatorUpdateEntry ∧ writepmap q = m) ∨ (pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l < N) ∨ (pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ todo q c ∧ (if userpmap c = writepmap q ∧ c ≠ q then actRank (pc c) else 0) < k) ⌝) := by
  tstart hNext hW h_TlbTodoInv h_TlbPLInv h_TlbPh2Inv_proc_needed h_TlbPh2Inv_proc_waiting h_TlbActiveInv
  thave_veil_temporal_lemma h1 := wfqI_next q m l N c k ⟨h_TlbTodoInv, h_TlbPLInv, h_TlbPh2Inv_proc_needed, h_TlbPh2Inv_proc_waiting⟩
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  · tassumption
  · tclear * -
    tmonotone
    unveil_temporal_wp
    on_goal 15 =>
      intro hg1 hg2 hg3
      have hlt := countP_drop_lt' l _ (fun c => w = c) w (h.2.2.1 w hg2) rfl hg2
      beta_reduce at hlt
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    all_goals
      intros
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  · tclear * - h_TlbActiveInv
    tmonotone
    unveil_temporal
    grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
end

-- lemma module WfqA_leads
section
set_option maxHeartbeats 8000000 in
veil_temporal_lemma wfqA_leads (q : processor) (m : pmap) (l : List processor) (N : Nat) (c : processor) (k : Nat) :
    (□ ⟨ NextStep ⟩ ∧ 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c ∨ ReactivateResponder c) ∧ □ ⌜ ∀ q c : processor, todo q c → pc c ≠ Boot ⌝ ∧ □ ⌜ ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → actionneeded p ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → (interrupt p ∨ (pc p = ResponderCheck ∨ pc p = ResponderDeactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderReactivate)) ⌝ ∧ □ ⌜ ∀ p : processor, active p ↔ ¬ (pc p = InitiatorLockPmap ∨ pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap ∨ pc p = InitiatorReactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction ∨ pc p = ResponderReactivate) ⌝) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ todo q c ∧ (if userpmap c = writepmap q ∧ c ≠ q then actRank (pc c) else 0) = k ∧ active c ∧ userpmap c = writepmap q ∧ c ≠ q ⌝ ↝ ⌜ (pc q = InitiatorUpdateEntry ∧ writepmap q = m) ∨ (pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l < N) ∨ (pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ todo q c ∧ (if userpmap c = writepmap q ∧ c ≠ q then actRank (pc c) else 0) < k) ⌝) := by
  tstart hNext hW h_TlbTodoInv h_TlbPLInv h_TlbPh2Inv_proc_needed h_TlbPh2Inv_proc_waiting h_TlbActiveInv
  thave_veil_temporal_lemma h1 := wfqA_next q m l N c k ⟨h_TlbTodoInv, h_TlbPLInv, h_TlbPh2Inv_proc_needed, h_TlbPh2Inv_proc_waiting⟩
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  · tassumption
  · tclear * - h_TlbActiveInv h_TlbTodoInv h_TlbPLInv h_TlbPh2Inv_proc_needed h_TlbPh2Inv_proc_waiting
    tmonotone
    unveil_temporal_wp
    all_goals
      intros
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  · tclear * - h_TlbActiveInv h_TlbTodoInv
    tmonotone
    unveil_temporal
    have hcpl := pcLabel_EnumClass.complete (s.pc c)
    grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
end

-- lemma module WfqStage
section
set_option maxHeartbeats 8000000 in
veil_temporal_lemma wfqStage (q : processor) (m : pmap) (l : List processor) :
    (□ ⟨ NextStep ⟩ ∧ (∀ c : processor, 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c ∨ ReactivateResponder c)) ∧ □ ⌜ ∀ p : processor, active p ↔ ¬ (pc p = InitiatorLockPmap ∨ pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap ∨ pc p = InitiatorReactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction ∨ pc p = ResponderReactivate) ⌝ ∧ □ ⌜ ∀ q c : processor, todo q c → pc c ≠ Boot ⌝ ∧ □ ⌜ ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → actionneeded p ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → (interrupt p ∨ (pc p = ResponderCheck ∨ pc p = ResponderDeactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderReactivate)) ⌝) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ⌝ ↝ ⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝) := by
  tstart hNext hWF h_TlbActiveInv h_TlbTodoInv h_TlbPLInv h_TlbPh2Inv_proc_needed h_TlbPh2Inv_proc_waiting
  thave hLat : ∀ (N : Nat), ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ⌝ ↝ ⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ by
    tapply Lentil.leads_to_lattice (show WellFounded (· < ·) from Nat.lt_wfRel.wf)
    tintro N
    thave hConv : ⌜ (pc q = InitiatorUpdateEntry ∧ writepmap q = m) ∨ (pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l < N) ⌝ ⇒ (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨ ∃ d, ⌞ d < N ⌟ ∧ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = d ⌝) by
      tclear * -
      tmonotone
      unveil_temporal
      rcases h with h | ⟨h1, h2, h3, h4⟩
      · exact Or.inl h
      · exact Or.inr ⟨_, h4, h1, h2, h3, rfl⟩
    tapply Lentil.leads_to_conseq_rhs hConv
    tclear hConv
    thave hSplit : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ⌝ ⇒ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ ∀ c, ¬ todo q c ⌝ ∨ ∃ c, ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ todo q c ⌝) by
      tclear * -
      tmonotone
      unveil_temporal
      grind
    tapply Lentil.leads_to_conseq_lhs hSplit
    tclear hSplit
    tapply Lentil.leads_to_or_lhs'
    tsplit_ands
    · thave hW := hWF q
      thave_veil_temporal_lemma h := wfqE_leads q m l N ⟨hNext, hW, h_TlbTodoInv⟩
      tassumption
    · tapply Lentil.leads_to_exists_lhs'
      tintro c
      thave hInner : ∀ (k : Nat), ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ todo q c ∧ (if userpmap c = writepmap q ∧ c ≠ q then actRank (pc c) else 0) = k ⌝ ↝ ⌜ (pc q = InitiatorUpdateEntry ∧ writepmap q = m) ∨ (pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l < N) ⌝ by
        tapply Lentil.leads_to_lattice (show WellFounded (· < ·) from Nat.lt_wfRel.wf)
        tintro k
        thave hConv2 : ⌜ (pc q = InitiatorUpdateEntry ∧ writepmap q = m) ∨ (pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l < N) ∨ (pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ todo q c ∧ (if userpmap c = writepmap q ∧ c ≠ q then actRank (pc c) else 0) < k) ⌝ ⇒ (⌜ (pc q = InitiatorUpdateEntry ∧ writepmap q = m) ∨ (pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l < N) ⌝ ∨ ∃ d, ⌞ d < k ⌟ ∧ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ todo q c ∧ (if userpmap c = writepmap q ∧ c ≠ q then actRank (pc c) else 0) = d ⌝) by
          tclear * -
          tmonotone
          unveil_temporal
          rcases h with h | h | ⟨h1, h2, h3, h4, h5, h6⟩
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨_, by grind, h1, h2, h3, h4, h5, rfl⟩
        tapply Lentil.leads_to_conseq_rhs hConv2
        tclear hConv2
        thave hSplit2 : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ todo q c ∧ (if userpmap c = writepmap q ∧ c ≠ q then actRank (pc c) else 0) = k ⌝ ⇒ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ todo q c ∧ (if userpmap c = writepmap q ∧ c ≠ q then actRank (pc c) else 0) = k ∧ (¬ active c ∨ userpmap c ≠ writepmap q ∨ c = q) ⌝ ∨ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ todo q c ∧ (if userpmap c = writepmap q ∧ c ≠ q then actRank (pc c) else 0) = k ∧ active c ∧ userpmap c = writepmap q ∧ c ≠ q ⌝) by
          tclear * -
          tmonotone
          unveil_temporal
          grind
        tapply Lentil.leads_to_conseq_lhs hSplit2
        tclear hSplit2
        tapply Lentil.leads_to_or_lhs'
        tsplit_ands
        · thave hW := hWF q
          thave_veil_temporal_lemma h := wfqI_leads q m l N c k ⟨hNext, hW, h_TlbTodoInv, h_TlbPLInv, h_TlbPh2Inv_proc_needed, h_TlbPh2Inv_proc_waiting, h_TlbActiveInv⟩
          tassumption
        · thave hW := hWF c
          thave_veil_temporal_lemma h := wfqA_leads q m l N c k ⟨hNext, hW, h_TlbTodoInv, h_TlbPLInv, h_TlbPh2Inv_proc_needed, h_TlbPh2Inv_proc_waiting, h_TlbActiveInv⟩
          tassumption
      thave hCover2 : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ todo q c ⌝ ⇒ ∃ (k : Nat), ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ∧ todo q c ∧ (if userpmap c = writepmap q ∧ c ≠ q then actRank (pc c) else 0) = k ⌝ by
        tclear * -
        tmonotone
        unveil_temporal
        exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, rfl⟩
      tapply Lentil.leads_to_conseq_lhs hCover2
      tapply Lentil.leads_to_exists_lhs' hInner
  thave hCover : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ⌝ ⇒ ∃ (N : Nat), ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ∧ List.countP (fun c => todo q c) l = N ⌝ by
    tclear * -
    tmonotone
    unveil_temporal
    exact ⟨_, h.1, h.2.1, h.2.2, rfl⟩
  tapply Lentil.leads_to_conseq_lhs hCover
  tapply Lentil.leads_to_exists_lhs' hLat
end

-- lemma module RelU
section
set_option maxHeartbeats 8000000 in
veil_temporal_lemma relU (q : processor) (m : pmap) :
    (□ ⟨ NextStep ⟩ ∧ 𝒲ℱ (BootProcessor q · ∨ MainCheckTlb q ∨ ChooseInitiator q ∨ SkipInitiator q ∨ HandleInterrupt q ∨ BeginShootdown q · ∨ AcquirePmapLock q ∨ SelectShootdownCpu q · ∨ ExitShootdownCpuLoop q ∨ CheckCpuPmap q ∨ AcquireActionLockForCpu q ∨ SetActionNeeded q ∨ UnlockActionForCpu q ∨ InterruptCpu q ∨ WaitForCpuQuiescence q · ∨ ExitQuiescenceLoop q ∨ UpdatePageEntry q · ∨ MaybeRefreshOwnTlb q ∨ UnlockPmap q ∨ ReactivateInitiator q ∨ CheckActionNeeded q ∨ DeactivateResponder q ∨ AcquireResponderActionLock q ∨ RefreshTlbFromPmap q ∨ ClearActionNeeded q ∨ UnlockResponderAction q ∨ ReactivateResponder q)) |-tl-
    (⌜ pc q = InitiatorUnlockPmap ∧ writepmap q = m ⌝ ↝ ⌜ ¬ plock m ⌝) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    case BootProcessor =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case MainCheckTlb =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case ChooseInitiator =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case SkipInitiator =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case HandleInterrupt =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case BeginShootdown =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case AcquirePmapLock =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case SelectShootdownCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case ExitShootdownCpuLoop =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case CheckCpuPmap =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case AcquireActionLockForCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case SetActionNeeded =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case UnlockActionForCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case InterruptCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case WaitForCpuQuiescence =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case ExitQuiescenceLoop =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case UpdatePageEntry =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case MaybeRefreshOwnTlb =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case UnlockPmap =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case ReactivateInitiator =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case CheckActionNeeded =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case DeactivateResponder =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case AcquireResponderActionLock =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case RefreshTlbFromPmap =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case ClearActionNeeded =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case UnlockResponderAction =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case ReactivateResponder =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals
      intros
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  · tclear * -
    tmonotone
    unveil_temporal
    grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
end

-- lemma module RelM
section
set_option maxHeartbeats 8000000 in
veil_temporal_lemma relM (q : processor) (m : pmap) :
    (□ ⟨ NextStep ⟩ ∧ 𝒲ℱ (BootProcessor q · ∨ MainCheckTlb q ∨ ChooseInitiator q ∨ SkipInitiator q ∨ HandleInterrupt q ∨ BeginShootdown q · ∨ AcquirePmapLock q ∨ SelectShootdownCpu q · ∨ ExitShootdownCpuLoop q ∨ CheckCpuPmap q ∨ AcquireActionLockForCpu q ∨ SetActionNeeded q ∨ UnlockActionForCpu q ∨ InterruptCpu q ∨ WaitForCpuQuiescence q · ∨ ExitQuiescenceLoop q ∨ UpdatePageEntry q · ∨ MaybeRefreshOwnTlb q ∨ UnlockPmap q ∨ ReactivateInitiator q ∨ CheckActionNeeded q ∨ DeactivateResponder q ∨ AcquireResponderActionLock q ∨ RefreshTlbFromPmap q ∨ ClearActionNeeded q ∨ UnlockResponderAction q ∨ ReactivateResponder q)) |-tl-
    (⌜ pc q = InitiatorMaybeRefreshOwnTlb ∧ writepmap q = m ⌝ ↝ ⌜ pc q = InitiatorUnlockPmap ∧ writepmap q = m ⌝) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    case BootProcessor =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case MainCheckTlb =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case ChooseInitiator =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case SkipInitiator =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case HandleInterrupt =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case BeginShootdown =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case AcquirePmapLock =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case SelectShootdownCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case ExitShootdownCpuLoop =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case CheckCpuPmap =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case AcquireActionLockForCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case SetActionNeeded =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case UnlockActionForCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case InterruptCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case WaitForCpuQuiescence =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case ExitQuiescenceLoop =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case UpdatePageEntry =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case MaybeRefreshOwnTlb =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case UnlockPmap =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case ReactivateInitiator =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case CheckActionNeeded =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case DeactivateResponder =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case AcquireResponderActionLock =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case RefreshTlbFromPmap =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case ClearActionNeeded =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case UnlockResponderAction =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case ReactivateResponder =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals
      intros
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  · tclear * -
    tmonotone
    unveil_temporal
    grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
end

-- lemma module RelE
section
set_option maxHeartbeats 8000000 in
veil_temporal_lemma relE (q : processor) (m : pmap) :
    (□ ⟨ NextStep ⟩ ∧ 𝒲ℱ (BootProcessor q · ∨ MainCheckTlb q ∨ ChooseInitiator q ∨ SkipInitiator q ∨ HandleInterrupt q ∨ BeginShootdown q · ∨ AcquirePmapLock q ∨ SelectShootdownCpu q · ∨ ExitShootdownCpuLoop q ∨ CheckCpuPmap q ∨ AcquireActionLockForCpu q ∨ SetActionNeeded q ∨ UnlockActionForCpu q ∨ InterruptCpu q ∨ WaitForCpuQuiescence q · ∨ ExitQuiescenceLoop q ∨ UpdatePageEntry q · ∨ MaybeRefreshOwnTlb q ∨ UnlockPmap q ∨ ReactivateInitiator q ∨ CheckActionNeeded q ∨ DeactivateResponder q ∨ AcquireResponderActionLock q ∨ RefreshTlbFromPmap q ∨ ClearActionNeeded q ∨ UnlockResponderAction q ∨ ReactivateResponder q)) |-tl-
    (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ↝ ⌜ pc q = InitiatorMaybeRefreshOwnTlb ∧ writepmap q = m ⌝) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    case BootProcessor =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case MainCheckTlb =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case ChooseInitiator =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case SkipInitiator =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case HandleInterrupt =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case BeginShootdown =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case AcquirePmapLock =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case SelectShootdownCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case ExitShootdownCpuLoop =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case CheckCpuPmap =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case AcquireActionLockForCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case SetActionNeeded =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case UnlockActionForCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case InterruptCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case WaitForCpuQuiescence =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case ExitQuiescenceLoop =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case UpdatePageEntry =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case MaybeRefreshOwnTlb =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case UnlockPmap =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case ReactivateInitiator =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case CheckActionNeeded =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case DeactivateResponder =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case AcquireResponderActionLock =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case RefreshTlbFromPmap =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case ClearActionNeeded =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case UnlockResponderAction =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
    case ReactivateResponder =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals
      intros
      (try split_ifs) <;> grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
  · tclear * -
    tmonotone
    unveil_temporal
    grind [isFS, isResp, isLP, actRank_Boot, actRank_MainCheck, actRank_MainChoose, actRank_MainHandleInterrupt, actRank_InitiatorDeactivate, actRank_InitiatorLockPmap, actRank_InitiatorForSend, actRank_InitiatorCheckCpuPmap, actRank_InitiatorLockAction, actRank_InitiatorSetActionNeeded, actRank_InitiatorUnlockAction, actRank_InitiatorInterrupt, actRank_InitiatorWaitForQuiescence, actRank_InitiatorUpdateEntry, actRank_InitiatorMaybeRefreshOwnTlb, actRank_InitiatorUnlockPmap, actRank_InitiatorReactivate, actRank_ResponderCheck, actRank_ResponderDeactivate, actRank_ResponderLockAction, actRank_ResponderRefreshTlb, actRank_ResponderClearActionNeeded, actRank_ResponderUnlockAction, actRank_ResponderReactivate]
end

-- lemma module RelLock
section
set_option maxHeartbeats 8000000 in
veil_temporal_lemma relLock (q : processor) (m : pmap) :
    (□ ⟨ NextStep ⟩ ∧ (∀ c : processor, 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c ∨ ReactivateResponder c)) ∧ □ ⌜ ∀ q : processor, (pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) → userpmap (currentcpu q) = writepmap q ⌝ ∧ □ ⌜ ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m ⌝ ∧ □ ⌜ ∀ c : processor, actionlock c ↔ ((pc c = ResponderRefreshTlb ∨ pc c = ResponderClearActionNeeded ∨ pc c = ResponderUnlockAction) ∨ ∃ q : processor, (pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction) ∧ currentcpu q = c) ⌝ ∧ □ ⌜ ∀ p q : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) → (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt ∨ pc q = InitiatorWaitForQuiescence ∨ pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb ∨ pc q = InitiatorUnlockPmap) → writepmap p = writepmap q → p = q ⌝ ∧ □ ⌜ ∀ p : processor, active p ↔ ¬ (pc p = InitiatorLockPmap ∨ pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap ∨ pc p = InitiatorReactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction ∨ pc p = ResponderReactivate) ⌝ ∧ □ ⌜ ∀ q c : processor, todo q c → pc c ≠ Boot ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → actionneeded p ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → (interrupt p ∨ (pc p = ResponderCheck ∨ pc p = ResponderDeactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderReactivate)) ⌝ ∧ □ ⌜ ∃ l : List processor, ∀ c, pc c ≠ Boot → c ∈ l ⌝) |-tl-
    (⌜ isLP (pc q) ∧ writepmap q = m ⌝ ↝ ⌜ ¬ plock m ⌝) := by
  tstart hNext hWF h_TlbMatchInv h_TlbPLInv h_TlbALInv h_TlbPLUniq h_TlbActiveInv h_TlbTodoInv h_TlbPh2Inv_proc_needed h_TlbPh2Inv_proc_waiting hFin
  thave hW := hWF q
  thave_veil_temporal_lemma hU := relU q m ⟨hNext, hW⟩
  thave_veil_temporal_lemma hM := relM q m ⟨hNext, hW⟩
  thave_veil_temporal_lemma hE := relE q m ⟨hNext, hW⟩
  thave hM' : ⌜ pc q = InitiatorMaybeRefreshOwnTlb ∧ writepmap q = m ⌝ ↝ ⌜ ¬ plock m ⌝ by
    tapply Lentil.leads_to_trans hM hU
  thave hE' : ⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ↝ ⌜ ¬ plock m ⌝ by
    tapply Lentil.leads_to_trans hE hM'
  thave hWq : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ↝ ⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ by
    thave hc : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ⇒ ∃ (l : List processor), ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ⌝ by
      tclear * - hFin h_TlbTodoInv
      tmonotone
      unveil_temporal
      obtain ⟨l, hl⟩ := hFin
      exact ⟨l, h.1, h.2, fun c hc => hl c (h_TlbTodoInv q c hc)⟩
    tapply Lentil.leads_to_conseq_lhs hc
    tapply Lentil.leads_to_exists_lhs'
    tintro l
    thave_veil_temporal_lemma h := wfqStage q m l ⟨hNext, hWF, h_TlbActiveInv, h_TlbTodoInv, h_TlbPLInv, h_TlbPh2Inv_proc_needed, h_TlbPh2Inv_proc_waiting⟩
    tassumption
  thave hWq' : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ↝ ⌜ ¬ plock m ⌝ by
    tapply Lentil.leads_to_trans hWq hE'
  thave hFs : ⌜ isFS (pc q) ∧ writepmap q = m ⌝ ↝ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ by
    thave hc : ⌜ isFS (pc q) ∧ writepmap q = m ⌝ ⇒ ∃ (l : List processor), ⌜ isFS (pc q) ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ⌝ by
      tclear * - hFin h_TlbTodoInv
      tmonotone
      unveil_temporal
      obtain ⟨l, hl⟩ := hFin
      exact ⟨l, h.1, h.2, fun c hc => hl c (h_TlbTodoInv q c hc)⟩
    tapply Lentil.leads_to_conseq_lhs hc
    tapply Lentil.leads_to_exists_lhs'
    tintro l
    thave_veil_temporal_lemma h := fsLoop q m l ⟨hNext, hWF, h_TlbMatchInv, h_TlbPLInv, h_TlbALInv, h_TlbPLUniq⟩
    tassumption
  thave hFs' : ⌜ isFS (pc q) ∧ writepmap q = m ⌝ ↝ ⌜ ¬ plock m ⌝ by
    tapply Lentil.leads_to_trans hFs hWq'
  thave hSplit : ⌜ isLP (pc q) ∧ writepmap q = m ⌝ ⇒ (⌜ isFS (pc q) ∧ writepmap q = m ⌝ ∨ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ∨ ⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨ ⌜ pc q = InitiatorMaybeRefreshOwnTlb ∧ writepmap q = m ⌝ ∨ ⌜ pc q = InitiatorUnlockPmap ∧ writepmap q = m ⌝) by
    tclear * -
    tmonotone
    unveil_temporal
    grind [isLP]
  tapply Lentil.leads_to_conseq_lhs hSplit
  tapply Lentil.leads_to_or_lhs'
  tsplit_ands
  · tassumption
  tapply Lentil.leads_to_or_lhs'
  tsplit_ands
  · tassumption
  tapply Lentil.leads_to_or_lhs'
  tsplit_ands
  · tassumption
  tapply Lentil.leads_to_or_lhs'
  tsplit_ands
  · tassumption
  · tassumption
end

-- lemma module RelAll
section
set_option maxHeartbeats 8000000 in
veil_temporal_lemma relAll (m : pmap) :
    (□ ⟨ NextStep ⟩ ∧ (∀ c : processor, 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c ∨ ReactivateResponder c)) ∧ □ ⌜ ∀ q : processor, (pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) → userpmap (currentcpu q) = writepmap q ⌝ ∧ □ ⌜ ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m ⌝ ∧ □ ⌜ ∀ c : processor, actionlock c ↔ ((pc c = ResponderRefreshTlb ∨ pc c = ResponderClearActionNeeded ∨ pc c = ResponderUnlockAction) ∨ ∃ q : processor, (pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction) ∧ currentcpu q = c) ⌝ ∧ □ ⌜ ∀ p q : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) → (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt ∨ pc q = InitiatorWaitForQuiescence ∨ pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb ∨ pc q = InitiatorUnlockPmap) → writepmap p = writepmap q → p = q ⌝ ∧ □ ⌜ ∀ p : processor, active p ↔ ¬ (pc p = InitiatorLockPmap ∨ pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap ∨ pc p = InitiatorReactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction ∨ pc p = ResponderReactivate) ⌝ ∧ □ ⌜ ∀ q c : processor, todo q c → pc c ≠ Boot ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → actionneeded p ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → (interrupt p ∨ (pc p = ResponderCheck ∨ pc p = ResponderDeactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderReactivate)) ⌝ ∧ □ ⌜ ∃ l : List processor, ∀ c, pc c ≠ Boot → c ∈ l ⌝) |-tl-
    (□ ◇ ⌜ ¬ plock m ⌝) := by
  tstart hNext hWF h_TlbMatchInv h_TlbPLInv h_TlbALInv h_TlbPLUniq h_TlbActiveInv h_TlbTodoInv h_TlbPh2Inv_proc_needed h_TlbPh2Inv_proc_waiting hFin
  thave hL : ⌜ plock m ⌝ ↝ ⌜ ¬ plock m ⌝ by
    thave hc : ⌜ plock m ⌝ ⇒ ∃ q, ⌜ isLP (pc q) ∧ writepmap q = m ⌝ by
      tclear * - h_TlbPLInv
      tmonotone
      unveil_temporal
      grind [isLP, isFS]
    tapply Lentil.leads_to_conseq_lhs hc
    tapply Lentil.leads_to_exists_lhs'
    tintro q
    thave_veil_temporal_lemma h := relLock q m ⟨hNext, hWF, h_TlbMatchInv, h_TlbPLInv, h_TlbALInv, h_TlbPLUniq, h_TlbActiveInv, h_TlbTodoInv, h_TlbPh2Inv_proc_needed, h_TlbPh2Inv_proc_waiting, hFin⟩
    tassumption
  tclear * - hL
  tunfold Lentil.leads_to at hL
  tmonotone
  tby_cases hp : ⌜ plock m ⌝
  · tapply hL hp
  · tapply Lentil.now_weaken_to_eventually
    tclear hL
    unveil_temporal
    exact hp
end

-- lemma module MainSimple
section
set_option maxHeartbeats 8000000 in
veil_temporal_lemma mainSimple (q : processor) (r : Nat) (hr : r ≠ 0 ∧ r ≠ 2 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 15) :
    (□ ⟨ NextStep ⟩ ∧ 𝒲ℱ (BootProcessor q · ∨ MainCheckTlb q ∨ ChooseInitiator q ∨ SkipInitiator q ∨ HandleInterrupt q ∨ BeginShootdown q · ∨ AcquirePmapLock q ∨ SelectShootdownCpu q · ∨ ExitShootdownCpuLoop q ∨ CheckCpuPmap q ∨ AcquireActionLockForCpu q ∨ SetActionNeeded q ∨ UnlockActionForCpu q ∨ InterruptCpu q ∨ WaitForCpuQuiescence q · ∨ ExitQuiescenceLoop q ∨ UpdatePageEntry q · ∨ MaybeRefreshOwnTlb q ∨ UnlockPmap q ∨ ReactivateInitiator q ∨ CheckActionNeeded q ∨ DeactivateResponder q ∨ AcquireResponderActionLock q ∨ RefreshTlbFromPmap q ∨ ClearActionNeeded q ∨ UnlockResponderAction q ∨ ReactivateResponder q)) |-tl-
    (⌜ mainRank (pc q) = r ⌝ ↝ ⌜ (pc q = MainCheck ∨ pc q = ResponderClearActionNeeded) ∨ mainRank (pc q) < r ⌝) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    case BootProcessor =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case MainCheckTlb =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ChooseInitiator =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case SkipInitiator =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case HandleInterrupt =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case BeginShootdown =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case AcquirePmapLock =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case SelectShootdownCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ExitShootdownCpuLoop =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case CheckCpuPmap =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case AcquireActionLockForCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case SetActionNeeded =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case UnlockActionForCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case InterruptCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case WaitForCpuQuiescence =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ExitQuiescenceLoop =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case UpdatePageEntry =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case MaybeRefreshOwnTlb =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case UnlockPmap =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ReactivateInitiator =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case CheckActionNeeded =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case DeactivateResponder =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case AcquireResponderActionLock =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case RefreshTlbFromPmap =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ClearActionNeeded =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case UnlockResponderAction =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ReactivateResponder =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals
      intros
      (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
  · tclear * -
    tmonotone
    unveil_temporal
    have hcpl := pcLabel_EnumClass.complete (s.pc q)
    grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
end

-- lemma module SfBoot
section
set_option maxHeartbeats 8000000 in
veil_temporal_lemma sfBoot (q : processor) :
    (□ ⟨ NextStep ⟩ ∧ 𝒮ℱ (BootProcessor q) ∧ □ ◇ ⌜ ¬ plock (default : pmap) ⌝) |-tl-
    (⌜ pc q = Boot ⌝ ↝ ⌜ pc q = MainCheck ⌝) := by
  tstart hNext hS hRel
  trevert hNext hS
  tapply Lentil.sf1_original'
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    case BootProcessor =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case MainCheckTlb =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ChooseInitiator =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case SkipInitiator =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case HandleInterrupt =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case BeginShootdown =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case AcquirePmapLock =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case SelectShootdownCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ExitShootdownCpuLoop =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case CheckCpuPmap =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case AcquireActionLockForCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case SetActionNeeded =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case UnlockActionForCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case InterruptCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case WaitForCpuQuiescence =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ExitQuiescenceLoop =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case UpdatePageEntry =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case MaybeRefreshOwnTlb =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case UnlockPmap =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ReactivateInitiator =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case CheckActionNeeded =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case DeactivateResponder =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case AcquireResponderActionLock =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case RefreshTlbFromPmap =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ClearActionNeeded =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case UnlockResponderAction =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ReactivateResponder =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals
      intros
      (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
  · tclear * - hRel
    tmonotone
    tintro hP
    tadvance hRel
    tapply Lentil.now_weaken_to_eventually
    thave hP' := Lentil.always_weaken hP
    tclear hP
    unveil_temporal
    grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
end

-- lemma module SfLockPmap
section
set_option maxHeartbeats 8000000 in
veil_temporal_lemma sfLockPmap (q : processor) (m : pmap) :
    (□ ⟨ NextStep ⟩ ∧ 𝒮ℱ (AcquirePmapLock q) ∧ □ ◇ ⌜ ¬ plock m ⌝) |-tl-
    (⌜ pc q = InitiatorLockPmap ∧ writepmap q = m ⌝ ↝ ⌜ pc q = InitiatorForSend ⌝) := by
  tstart hNext hS hRel
  trevert hNext hS
  tapply Lentil.sf1_original'
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    case BootProcessor =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case MainCheckTlb =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ChooseInitiator =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case SkipInitiator =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case HandleInterrupt =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case BeginShootdown =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case AcquirePmapLock =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case SelectShootdownCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ExitShootdownCpuLoop =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case CheckCpuPmap =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case AcquireActionLockForCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case SetActionNeeded =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case UnlockActionForCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case InterruptCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case WaitForCpuQuiescence =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ExitQuiescenceLoop =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case UpdatePageEntry =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case MaybeRefreshOwnTlb =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case UnlockPmap =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ReactivateInitiator =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case CheckActionNeeded =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case DeactivateResponder =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case AcquireResponderActionLock =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case RefreshTlbFromPmap =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ClearActionNeeded =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case UnlockResponderAction =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ReactivateResponder =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals
      intros
      (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
  · tclear * - hRel
    tmonotone
    tintro hP
    tadvance hRel
    tapply Lentil.now_weaken_to_eventually
    thave hP' := Lentil.always_weaken hP
    tclear hP
    unveil_temporal
    all_goals grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
end

-- lemma module SfRLock
section
set_option maxHeartbeats 8000000 in
veil_temporal_lemma sfRLock (q : processor) (m : pmap) :
    (□ ⟨ NextStep ⟩ ∧ 𝒮ℱ (AcquireResponderActionLock q) ∧ □ ◇ ⌜ ¬ plock m ⌝) |-tl-
    (⌜ pc q = ResponderLockAction ∧ userpmap q = m ⌝ ↝ ⌜ pc q = ResponderRefreshTlb ⌝) := by
  tstart hNext hS hRel
  trevert hNext hS
  tapply Lentil.sf1_original'
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    case BootProcessor =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case MainCheckTlb =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ChooseInitiator =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case SkipInitiator =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case HandleInterrupt =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case BeginShootdown =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case AcquirePmapLock =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case SelectShootdownCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ExitShootdownCpuLoop =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case CheckCpuPmap =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case AcquireActionLockForCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case SetActionNeeded =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case UnlockActionForCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case InterruptCpu =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case WaitForCpuQuiescence =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ExitQuiescenceLoop =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case UpdatePageEntry =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case MaybeRefreshOwnTlb =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case UnlockPmap =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ReactivateInitiator =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case CheckActionNeeded =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case DeactivateResponder =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case AcquireResponderActionLock =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case RefreshTlbFromPmap =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ClearActionNeeded =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case UnlockResponderAction =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
    case ReactivateResponder =>
      intros
      by_cases hq : p = q
      · subst hq
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      · simp -failIfUnchanged only [hq, Ne.symm hq, false_and, and_false, ↓reduceIte]
        (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals
      intros
      (try split_ifs) <;> grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
  · tclear * - hRel
    tmonotone
    tintro hP
    tadvance hRel
    tapply Lentil.now_weaken_to_eventually
    thave hP' := Lentil.always_weaken hP
    tclear hP
    unveil_temporal
    all_goals grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
end

-- lemma module MainInv
section
theorem mainRank_eq_0 {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] (x : pcLabel) (h : mainRank x = 0) : x = pcLabel_EnumClass.MainCheck ∨ x = pcLabel_EnumClass.ResponderClearActionNeeded := by
  rcases pcLabel_EnumClass.complete x with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc <;> subst hc <;> simp_all [isFS, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]

theorem mainRank_eq_2 {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] (x : pcLabel) (h : mainRank x = 2) : x = pcLabel_EnumClass.ResponderLockAction := by
  rcases pcLabel_EnumClass.complete x with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc <;> subst hc <;> simp_all [isFS, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]

theorem mainRank_eq_10 {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] (x : pcLabel) (h : mainRank x = 10) : x = pcLabel_EnumClass.InitiatorWaitForQuiescence := by
  rcases pcLabel_EnumClass.complete x with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc <;> subst hc <;> simp_all [isFS, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]

theorem mainRank_eq_11 {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] (x : pcLabel) (h : mainRank x = 11) : isFS x := by
  rcases pcLabel_EnumClass.complete x with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc <;> subst hc <;> simp_all [isFS, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]

theorem mainRank_eq_12 {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] (x : pcLabel) (h : mainRank x = 12) : x = pcLabel_EnumClass.InitiatorLockPmap := by
  rcases pcLabel_EnumClass.complete x with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc <;> subst hc <;> simp_all [isFS, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]

theorem mainRank_eq_15 {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] (x : pcLabel) (h : mainRank x = 15) : x = pcLabel_EnumClass.Boot := by
  rcases pcLabel_EnumClass.complete x with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc <;> subst hc <;> simp_all [isFS, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
end

-- lemma module MainProg
section
set_option maxHeartbeats 8000000 in
veil_temporal_lemma mainProg (q : processor) :
    (□ ⟨ NextStep ⟩ ∧ (∀ c : processor, 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c ∨ ReactivateResponder c)) ∧ □ ⌜ ∀ q : processor, (pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) → userpmap (currentcpu q) = writepmap q ⌝ ∧ □ ⌜ ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m ⌝ ∧ □ ⌜ ∀ c : processor, actionlock c ↔ ((pc c = ResponderRefreshTlb ∨ pc c = ResponderClearActionNeeded ∨ pc c = ResponderUnlockAction) ∨ ∃ q : processor, (pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction) ∧ currentcpu q = c) ⌝ ∧ □ ⌜ ∀ p q : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) → (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt ∨ pc q = InitiatorWaitForQuiescence ∨ pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb ∨ pc q = InitiatorUnlockPmap) → writepmap p = writepmap q → p = q ⌝ ∧ □ ⌜ ∀ p : processor, active p ↔ ¬ (pc p = InitiatorLockPmap ∨ pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap ∨ pc p = InitiatorReactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction ∨ pc p = ResponderReactivate) ⌝ ∧ □ ⌜ ∀ q c : processor, todo q c → pc c ≠ Boot ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → actionneeded p ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → (interrupt p ∨ (pc p = ResponderCheck ∨ pc p = ResponderDeactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderReactivate)) ⌝ ∧ □ ⌜ ∃ l : List processor, ∀ c, pc c ≠ Boot → c ∈ l ⌝ ∧ 𝒮ℱ (BootProcessor q) ∧ 𝒮ℱ (AcquirePmapLock q) ∧ 𝒮ℱ (AcquireResponderActionLock q) ∧ (∀ m : pmap, □ ◇ ⌜ ¬ plock m ⌝)) |-tl-
    (□ ◇ ⌜ pc q = MainCheck ∨ pc q = ResponderClearActionNeeded ⌝) := by
  tstart hNext hWF h_TlbMatchInv h_TlbPLInv h_TlbALInv h_TlbPLUniq h_TlbActiveInv h_TlbTodoInv h_TlbPh2Inv_proc_needed h_TlbPh2Inv_proc_waiting hFin hSb hSa hSr hRel
  thave hLat : ∀ (r : Nat), ⌜ mainRank (pc q) = r ⌝ ↝ ⌜ pc q = MainCheck ∨ pc q = ResponderClearActionNeeded ⌝ by
    tapply Lentil.leads_to_lattice (show WellFounded (· < ·) from Nat.lt_wfRel.wf)
    tintro r
    thave hConv : ⌜ (pc q = MainCheck ∨ pc q = ResponderClearActionNeeded) ∨ mainRank (pc q) < r ⌝ ⇒ (⌜ pc q = MainCheck ∨ pc q = ResponderClearActionNeeded ⌝ ∨ ∃ d, ⌞ d < r ⌟ ∧ ⌜ mainRank (pc q) = d ⌝) by
      tclear * -
      tmonotone
      unveil_temporal
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨_, h, rfl⟩
    tapply Lentil.leads_to_conseq_rhs hConv
    tclear hConv
    by_cases h0 : r = 0
    · subst h0
      tapply Lentil.leads_to_of_always_implies
      tclear * -
      tmonotone
      unveil_temporal
      exact Or.inl (mainRank_eq_0 _ h)
    by_cases h15 : r = 15
    · subst h15
      thave hB : ⌜ mainRank (pc q) = 15 ⌝ ⇒ ⌜ pc q = Boot ⌝ by
        tclear * -
        tmonotone
        unveil_temporal
        exact mainRank_eq_15 _ h
      thave hRd := hRel (default : pmap)
      thave_veil_temporal_lemma hS := sfBoot q ⟨hNext, hSb, hRd⟩
      thave hDone : ⌜ pc q = MainCheck ⌝ ⇒ ⌜ (pc q = MainCheck ∨ pc q = ResponderClearActionNeeded) ∨ mainRank (pc q) < 15 ⌝ by
        tclear * -
        tmonotone
        unveil_temporal
        grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      tapply Lentil.leads_to_conseq hB hDone hS
    by_cases h12 : r = 12
    · subst h12
      thave hB : ⌜ mainRank (pc q) = 12 ⌝ ⇒ ∃ (m : pmap), ⌜ pc q = InitiatorLockPmap ∧ writepmap q = m ⌝ by
        tclear * -
        tmonotone
        unveil_temporal
        exact ⟨_, mainRank_eq_12 _ h, rfl⟩
      tapply Lentil.leads_to_conseq_lhs hB
      tapply Lentil.leads_to_exists_lhs'
      tintro m
      thave hRm := hRel m
      thave_veil_temporal_lemma hS := sfLockPmap q m ⟨hNext, hSa, hRm⟩
      thave hDone : ⌜ pc q = InitiatorForSend ⌝ ⇒ ⌜ (pc q = MainCheck ∨ pc q = ResponderClearActionNeeded) ∨ mainRank (pc q) < 12 ⌝ by
        tclear * -
        tmonotone
        unveil_temporal
        grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      tapply Lentil.leads_to_conseq_rhs hDone hS
    by_cases h2 : r = 2
    · subst h2
      thave hB : ⌜ mainRank (pc q) = 2 ⌝ ⇒ ∃ (m : pmap), ⌜ pc q = ResponderLockAction ∧ userpmap q = m ⌝ by
        tclear * -
        tmonotone
        unveil_temporal
        exact ⟨_, mainRank_eq_2 _ h, rfl⟩
      tapply Lentil.leads_to_conseq_lhs hB
      tapply Lentil.leads_to_exists_lhs'
      tintro m
      thave hRm := hRel m
      thave_veil_temporal_lemma hS := sfRLock q m ⟨hNext, hSr, hRm⟩
      thave hDone : ⌜ pc q = ResponderRefreshTlb ⌝ ⇒ ⌜ (pc q = MainCheck ∨ pc q = ResponderClearActionNeeded) ∨ mainRank (pc q) < 2 ⌝ by
        tclear * -
        tmonotone
        unveil_temporal
        grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      tapply Lentil.leads_to_conseq_rhs hDone hS
    by_cases h11 : r = 11
    · subst h11
      thave hB : ⌜ mainRank (pc q) = 11 ⌝ ⇒ ∃ (m : pmap) (l : List processor), ⌜ isFS (pc q) ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ⌝ by
        tclear * - hFin h_TlbTodoInv
        tmonotone
        unveil_temporal
        obtain ⟨l, hl⟩ := hFin
        exact ⟨_, l, mainRank_eq_11 _ h, rfl, fun c hc => hl c (h_TlbTodoInv q c hc)⟩
      tapply Lentil.leads_to_conseq_lhs hB
      tapply Lentil.leads_to_exists_lhs'
      tintro m
      tapply Lentil.leads_to_exists_lhs'
      tintro l
      thave_veil_temporal_lemma hS := fsLoop q m l ⟨hNext, hWF, h_TlbMatchInv, h_TlbPLInv, h_TlbALInv, h_TlbPLUniq⟩
      thave hDone : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ⇒ ⌜ (pc q = MainCheck ∨ pc q = ResponderClearActionNeeded) ∨ mainRank (pc q) < 11 ⌝ by
        tclear * -
        tmonotone
        unveil_temporal
        grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      tapply Lentil.leads_to_conseq_rhs hDone hS
    by_cases h10 : r = 10
    · subst h10
      thave hB : ⌜ mainRank (pc q) = 10 ⌝ ⇒ ∃ (m : pmap) (l : List processor), ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ c, todo q c → c ∈ l) ⌝ by
        tclear * - hFin h_TlbTodoInv
        tmonotone
        unveil_temporal
        obtain ⟨l, hl⟩ := hFin
        exact ⟨_, l, mainRank_eq_10 _ h, rfl, fun c hc => hl c (h_TlbTodoInv q c hc)⟩
      tapply Lentil.leads_to_conseq_lhs hB
      tapply Lentil.leads_to_exists_lhs'
      tintro m
      tapply Lentil.leads_to_exists_lhs'
      tintro l
      thave_veil_temporal_lemma hS := wfqStage q m l ⟨hNext, hWF, h_TlbActiveInv, h_TlbTodoInv, h_TlbPLInv, h_TlbPh2Inv_proc_needed, h_TlbPh2Inv_proc_waiting⟩
      thave hDone : ⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ⇒ ⌜ (pc q = MainCheck ∨ pc q = ResponderClearActionNeeded) ∨ mainRank (pc q) < 10 ⌝ by
        tclear * -
        tmonotone
        unveil_temporal
        grind [isFS, isResp, isLP, mainRank_Boot, mainRank_MainCheck, mainRank_MainChoose, mainRank_MainHandleInterrupt, mainRank_InitiatorDeactivate, mainRank_InitiatorLockPmap, mainRank_InitiatorForSend, mainRank_InitiatorCheckCpuPmap, mainRank_InitiatorLockAction, mainRank_InitiatorSetActionNeeded, mainRank_InitiatorUnlockAction, mainRank_InitiatorInterrupt, mainRank_InitiatorWaitForQuiescence, mainRank_InitiatorUpdateEntry, mainRank_InitiatorMaybeRefreshOwnTlb, mainRank_InitiatorUnlockPmap, mainRank_InitiatorReactivate, mainRank_ResponderCheck, mainRank_ResponderDeactivate, mainRank_ResponderLockAction, mainRank_ResponderRefreshTlb, mainRank_ResponderClearActionNeeded, mainRank_ResponderUnlockAction, mainRank_ResponderReactivate]
      tapply Lentil.leads_to_conseq_rhs hDone hS
    thave hW := hWF q
    thave_veil_temporal_lemma hS := mainSimple q r ⟨h0, h2, h10, h11, h12, h15⟩ ⟨hNext, hW⟩
    tassumption
  thave hL : (∃ (r : Nat), ⌜ mainRank (pc q) = r ⌝) ↝ ⌜ pc q = MainCheck ∨ pc q = ResponderClearActionNeeded ⌝ by
    tapply Lentil.leads_to_exists_lhs' hLat
  tclear * - hL
  tunfold Lentil.leads_to at hL
  tmonotone
  tapply hL
  tclear hL
  unveil_temporal
  exact ⟨_, rfl⟩
end

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [NonStarvation]
  set_option veil.temporal.moduleAtoms true in
    tintro hFair
    temporal_named_invariants [TlbMatchInv, TlbPLInv, TlbALInv, TlbPLUniq, TlbActiveInv, TlbTodoInv, TlbPh2Inv_proc_needed, TlbPh2Inv_proc_waiting]
    -- Only finitely many processors have left `Boot` at any time (the run starts with all at `Boot`
    -- and a step moves one processor), so every `todo` row is covered by a list.
    thave hFin : □ ⌜ ∃ l : List processor, ∀ c, pc c ≠ Boot → c ∈ l ⌝ by
      tclear * - hInit hNext
      trewrite [Lentil.always_induction]
      tsplit_ands
      · tclear * - hInit
        unveil_temporal
        refine ⟨[], ?_⟩
        grind
      · tclear * - hNext
        tmonotone
        tintro hP
        unveil_temporal_wp
        all_goals (obtain ⟨l, hl⟩ := hP; intros; first | exact ⟨p :: l, by grind⟩ | (split <;> exact ⟨p :: l, by grind⟩))
    -- Weak fairness of every processor's group of actions.
    thave hWF : ∀ (c : processor), 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c ∨ ReactivateResponder c) by
      tintro c
      tobtain ⟨h, -, -, -⟩ := hFair c
      tassumption
    -- Every pmap lock is free infinitely often: its holder finishes its shootdown (`relAll`).
    thave hRel : ∀ (m : pmap), □ ◇ ⌜ ¬ plock m ⌝ by
      tintro m
      thave_veil_temporal_lemma h := relAll m ⟨hNext, hWF, h_TlbMatchInv, h_TlbPLInv, h_TlbALInv, h_TlbPLUniq, h_TlbActiveInv, h_TlbTodoInv, h_TlbPh2Inv_proc_needed, h_TlbPh2Inv_proc_waiting, hFin⟩
      tassumption
    tintro p
    tobtain ⟨-, hSb, hSa, hSr⟩ := hFair p
    -- Progress of `p` along `mainRank` (`mainProg`).
    thave_veil_temporal_lemma h := mainProg p ⟨hNext, hWF, h_TlbMatchInv, h_TlbPLInv, h_TlbALInv, h_TlbPLUniq, h_TlbActiveInv, h_TlbTodoInv, h_TlbPh2Inv_proc_needed, h_TlbPh2Inv_proc_waiting, hFin, hSb, hSa, hSr, hRel⟩
    tassumption

end ivyTLB
