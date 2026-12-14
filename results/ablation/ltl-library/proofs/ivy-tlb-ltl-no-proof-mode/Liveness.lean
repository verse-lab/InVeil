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

-- lemma module tlb_gen
section
theorem tlb_wf1_gen {A B En By : ℕ → Prop}
    (hwf : ∀ k, (∀ j, En (k + j)) → ∃ j, By (k + j))
    (hstay : ∀ k, A k → A (k + 1) ∨ B (k + 1))
    (hby : ∀ k, A k → By k → B (k + 1))
    (hen : ∀ k, A k → En k) :
    ∀ k, A k → ∃ j, B (k + j) := by
  intro k hA
  by_contra hno
  have hno' : ∀ j, ¬ B (k + j) := fun j hj => hno ⟨j, hj⟩
  have hall : ∀ j, A (k + j) := by
    intro j
    induction j with
    | zero => simpa using hA
    | succ n ih =>
      rcases hstay _ ih with h | h
      · rw [← Nat.add_assoc]; exact h
      · exact absurd (by rw [← Nat.add_assoc]; exact h) (hno' (n + 1))
  obtain ⟨j, hj⟩ := hwf k (fun j => hen _ (hall j))
  exact hno' (j + 1) (by rw [← Nat.add_assoc]; exact hby _ (hall j) hj)

theorem tlb_wf1_ev {A B En By : ℕ → Prop}
    (hwf : ∀ k, (∀ j, En (k + j)) → ∃ j, By (k + j))
    (hstay : ∀ k, A k → A (k + 1) ∨ B (k + 1))
    (hby : ∀ k, A k → By k → B (k + 1))
    (hen : ∀ k, (∀ j, A (k + j)) → ∃ k', ∀ j, En (k + k' + j)) :
    ∀ k, A k → ∃ j, B (k + j) := by
  intro k hA
  by_contra hno
  have hno' : ∀ j, ¬ B (k + j) := fun j hj => hno ⟨j, hj⟩
  have hall : ∀ j, A (k + j) := by
    intro j
    induction j with
    | zero => simpa using hA
    | succ n ih =>
      rcases hstay _ ih with h | h
      · rw [← Nat.add_assoc]; exact h
      · exact absurd (by rw [← Nat.add_assoc]; exact h) (hno' (n + 1))
  obtain ⟨k', hk'⟩ := hen k hall
  obtain ⟨j, hj⟩ := hwf (k + k') hk'
  have hA' : A (k + k' + j) := by
    have := hall (k' + j)
    rwa [← Nat.add_assoc] at this
  have hB := hby _ hA' hj
  exact hno' (k' + j + 1) (by rw [show k + (k' + j + 1) = k + k' + j + 1 by omega]; exact hB)

theorem tlb_eventually_const (g : ℕ → ℕ) (h : ∀ j, g (j + 1) ≤ g j) :
    ∃ k', ∀ j, g (k' + j) = g k' := by
  have hmono : ∀ a d, g (a + d) ≤ g a := by
    intro a d
    induction d with
    | zero => simp
    | succ n ih => exact le_trans (by rw [← Nat.add_assoc]; exact h (a + n)) ih
  suffices H : ∀ v, ∀ k, g k = v → ∃ k', ∀ j, g (k' + j) = g k' from H _ 0 rfl
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro k hk
    by_cases hc : ∀ j, g (k + j) = g k
    · exact ⟨k, hc⟩
    · push_neg at hc
      obtain ⟨j, hj⟩ := hc
      have hlt : g (k + j) < v := by
        have := hmono k j
        omega
      exact ih (g (k + j)) hlt (k + j) rfl

theorem tlb_leads_trans {A B C : ℕ → Prop}
    (h1 : ∀ k, A k → ∃ j, B (k + j)) (h2 : ∀ k, B k → ∃ j, C (k + j)) :
    ∀ k, A k → ∃ j, C (k + j) := by
  intro k hA
  obtain ⟨j1, hj1⟩ := h1 k hA
  obtain ⟨j2, hj2⟩ := h2 _ hj1
  exact ⟨j1 + j2, by rw [← Nat.add_assoc]; exact hj2⟩
end

invariant [TlbNoError]
  ¬ error

-- The model's safety clause, derived in one state from the given clause.
derive [NoError] from [TlbNoError]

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
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- lemma module tlb_defs
section
def tlbLR {L : Type} [pcLabel_EnumClass L] (x : L) : Prop :=
  x = InitiatorForSend ∨ x = InitiatorCheckCpuPmap ∨ x = InitiatorLockAction ∨
  x = InitiatorSetActionNeeded ∨ x = InitiatorUnlockAction ∨ x = InitiatorInterrupt ∨
  x = InitiatorWaitForQuiescence ∨ x = InitiatorUpdateEntry ∨ x = InitiatorMaybeRefreshOwnTlb ∨
  x = InitiatorUnlockPmap

def tlbInactive {L : Type} [pcLabel_EnumClass L] (x : L) : Prop :=
  x = InitiatorLockPmap ∨ x = InitiatorForSend ∨ x = InitiatorCheckCpuPmap ∨ x = InitiatorLockAction ∨
  x = InitiatorSetActionNeeded ∨ x = InitiatorUnlockAction ∨ x = InitiatorInterrupt ∨
  x = InitiatorWaitForQuiescence ∨ x = InitiatorUpdateEntry ∨ x = InitiatorMaybeRefreshOwnTlb ∨
  x = InitiatorUnlockPmap ∨ x = InitiatorReactivate ∨ x = ResponderLockAction ∨
  x = ResponderRefreshTlb ∨ x = ResponderClearActionNeeded ∨ x = ResponderUnlockAction ∨
  x = ResponderReactivate

def tlbUncond {L : Type} [pcLabel_EnumClass L] (x : L) : Prop :=
  x = MainCheck ∨ x = MainChoose ∨ x = MainHandleInterrupt ∨ x = InitiatorDeactivate ∨
  x = InitiatorForSend ∨ x = InitiatorCheckCpuPmap ∨ x = InitiatorSetActionNeeded ∨
  x = InitiatorUnlockAction ∨ x = InitiatorInterrupt ∨ x = InitiatorUpdateEntry ∨
  x = InitiatorMaybeRefreshOwnTlb ∨ x = InitiatorUnlockPmap ∨ x = InitiatorReactivate ∨
  x = ResponderCheck ∨ x = ResponderDeactivate ∨ x = ResponderRefreshTlb ∨
  x = ResponderClearActionNeeded ∨ x = ResponderUnlockAction ∨ x = ResponderReactivate

def tlbPhi {L : Type} [DecidableEq L] [pcLabel_EnumClass L] (x : L) : ℕ :=
  if x = ResponderLockAction then 0
  else if x = ResponderDeactivate then 1
  else if x = ResponderCheck then 2
  else if x = ResponderReactivate ∨ x = MainHandleInterrupt then 3
  else if x = InitiatorLockPmap ∨ x = InitiatorForSend ∨ x = InitiatorCheckCpuPmap ∨
      x = InitiatorLockAction ∨ x = InitiatorSetActionNeeded ∨ x = InitiatorUnlockAction ∨
      x = InitiatorInterrupt ∨ x = InitiatorWaitForQuiescence ∨ x = InitiatorUpdateEntry ∨
      x = InitiatorMaybeRefreshOwnTlb ∨ x = InitiatorUnlockPmap ∨ x = InitiatorReactivate then 4
  else if x = InitiatorDeactivate then 5
  else if x = MainChoose then 6
  else if x = MainCheck then 7
  else 8

def tlbSimple {P M L : Type} [pcLabel_EnumClass L] (pc : ℕ → P → L) (up wp : ℕ → P → M)
    (cur : ℕ → P → P) (todo : ℕ → P → P → Bool) (q : P) (k : ℕ) (A B : L) : Prop :=
  pc k q = A ∧ pc (k+1) q = B ∧ (∀ x, x ≠ q → pc (k+1) x = pc k x) ∧
  up (k+1) = up k ∧ wp (k+1) = wp k ∧ cur (k+1) = cur k ∧ todo (k+1) = todo k

def tlbStep {P M L : Type} [pcLabel_EnumClass L] (pc : ℕ → P → L) (up wp : ℕ → P → M)
    (cur : ℕ → P → P) (todo : ℕ → P → P → Bool) (an intr al : ℕ → P → Bool)
    (pl : ℕ → M → Bool) (q : P) (k : ℕ) : Prop :=
  -- BootProcessor
  (pc k q = Boot ∧ pc (k+1) q = MainCheck ∧ (∀ x, x ≠ q → pc (k+1) x = pc k x) ∧
    (∀ x, x ≠ q → up (k+1) x = up k x) ∧ wp (k+1) = wp k ∧ cur (k+1) = cur k ∧ todo (k+1) = todo k) ∨
  -- MainCheckTlb, ChooseInitiator, SkipInitiator
  tlbSimple pc up wp cur todo q k MainCheck MainChoose ∨
  tlbSimple pc up wp cur todo q k MainChoose InitiatorDeactivate ∨
  tlbSimple pc up wp cur todo q k MainChoose MainHandleInterrupt ∨
  -- HandleInterrupt
  (pc k q = MainHandleInterrupt ∧
    ((intr k q = true ∧ pc (k+1) q = ResponderCheck) ∨ (intr k q = false ∧ pc (k+1) q = MainCheck)) ∧
    (∀ x, x ≠ q → pc (k+1) x = pc k x) ∧
    up (k+1) = up k ∧ wp (k+1) = wp k ∧ cur (k+1) = cur k ∧ todo (k+1) = todo k) ∨
  -- BeginShootdown
  (pc k q = InitiatorDeactivate ∧ pc (k+1) q = InitiatorLockPmap ∧ (∀ x, x ≠ q → pc (k+1) x = pc k x) ∧
    up (k+1) = up k ∧ (∀ x, x ≠ q → wp (k+1) x = wp k x) ∧ cur (k+1) = cur k ∧ todo (k+1) = todo k) ∨
  -- AcquirePmapLock
  (pc k q = InitiatorLockPmap ∧ pc (k+1) q = InitiatorForSend ∧ (∀ x, x ≠ q → pc (k+1) x = pc k x) ∧
    up (k+1) = up k ∧ wp (k+1) = wp k ∧ cur (k+1) = cur k ∧
    (∀ x, x ≠ q → ∀ y, todo (k+1) x y = todo k x y)) ∨
  -- SelectShootdownCpu
  (∃ c, pc k q = InitiatorForSend ∧ todo k q c = true ∧ pc (k+1) q = InitiatorCheckCpuPmap ∧
    (∀ x, x ≠ q → pc (k+1) x = pc k x) ∧ up (k+1) = up k ∧ wp (k+1) = wp k ∧
    (∀ x, x ≠ q → cur (k+1) x = cur k x) ∧
    todo (k+1) q c = false ∧ (∀ x y, (x ≠ q ∨ y ≠ c) → todo (k+1) x y = todo k x y)) ∨
  -- ExitShootdownCpuLoop
  (pc k q = InitiatorForSend ∧ pc (k+1) q = InitiatorWaitForQuiescence ∧
    (∀ x, x ≠ q → pc (k+1) x = pc k x) ∧ up (k+1) = up k ∧ wp (k+1) = wp k ∧ cur (k+1) = cur k ∧
    (∀ x, x ≠ q → ∀ y, todo (k+1) x y = todo k x y)) ∨
  -- CheckCpuPmap
  (pc k q = InitiatorCheckCpuPmap ∧
    (pc (k+1) q = InitiatorLockAction ∨ pc (k+1) q = InitiatorForSend) ∧
    (∀ x, x ≠ q → pc (k+1) x = pc k x) ∧
    up (k+1) = up k ∧ wp (k+1) = wp k ∧ cur (k+1) = cur k ∧ todo (k+1) = todo k) ∨
  -- AcquireActionLockForCpu
  (al k (cur k q) = false ∧ tlbSimple pc up wp cur todo q k InitiatorLockAction InitiatorSetActionNeeded) ∨
  -- SetActionNeeded, UnlockActionForCpu, InterruptCpu
  tlbSimple pc up wp cur todo q k InitiatorSetActionNeeded InitiatorUnlockAction ∨
  tlbSimple pc up wp cur todo q k InitiatorUnlockAction InitiatorInterrupt ∨
  tlbSimple pc up wp cur todo q k InitiatorInterrupt InitiatorForSend ∨
  -- WaitForCpuQuiescence
  (∃ c, pc k q = InitiatorWaitForQuiescence ∧ todo k q c = true ∧ pc (k+1) = pc k ∧
    up (k+1) = up k ∧ wp (k+1) = wp k ∧ cur (k+1) = cur k ∧
    todo (k+1) q c = false ∧ (∀ x y, (x ≠ q ∨ y ≠ c) → todo (k+1) x y = todo k x y)) ∨
  -- ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap, ReactivateInitiator
  tlbSimple pc up wp cur todo q k InitiatorWaitForQuiescence InitiatorUpdateEntry ∨
  tlbSimple pc up wp cur todo q k InitiatorUpdateEntry InitiatorMaybeRefreshOwnTlb ∨
  tlbSimple pc up wp cur todo q k InitiatorMaybeRefreshOwnTlb InitiatorUnlockPmap ∨
  tlbSimple pc up wp cur todo q k InitiatorUnlockPmap InitiatorReactivate ∨
  tlbSimple pc up wp cur todo q k InitiatorReactivate MainHandleInterrupt ∨
  -- CheckActionNeeded
  (pc k q = ResponderCheck ∧
    ((an k q = true ∧ pc (k+1) q = ResponderDeactivate) ∨ (an k q = false ∧ pc (k+1) q = MainCheck)) ∧
    (∀ x, x ≠ q → pc (k+1) x = pc k x) ∧
    up (k+1) = up k ∧ wp (k+1) = wp k ∧ cur (k+1) = cur k ∧ todo (k+1) = todo k) ∨
  -- DeactivateResponder
  tlbSimple pc up wp cur todo q k ResponderDeactivate ResponderLockAction ∨
  -- AcquireResponderActionLock
  (pl k (up k q) = false ∧ tlbSimple pc up wp cur todo q k ResponderLockAction ResponderRefreshTlb) ∨
  -- RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
  tlbSimple pc up wp cur todo q k ResponderRefreshTlb ResponderClearActionNeeded ∨
  tlbSimple pc up wp cur todo q k ResponderClearActionNeeded ResponderUnlockAction ∨
  tlbSimple pc up wp cur todo q k ResponderUnlockAction ResponderReactivate ∨
  tlbSimple pc up wp cur todo q k ResponderReactivate ResponderCheck

structure TlbHyps {P M L : Type} [pcLabel_EnumClass L]
    (pc : ℕ → P → L) (up wp : ℕ → P → M) (cur : ℕ → P → P) (todo : ℕ → P → P → Bool)
    (an intr act al : ℕ → P → Bool) (pl : ℕ → M → Bool) (By En : P → ℕ → Prop) : Prop where
  step : ∀ k, ∃ a, tlbStep pc up wp cur todo an intr al pl a k
  byStep : ∀ q k, By q k → tlbStep pc up wp cur todo an intr al pl q k
  wf : ∀ q k, (∀ j, En q (k + j)) → ∃ j, By q (k + j)
  enUncond : ∀ q k, tlbUncond (pc k q) → En q k
  enLockAction : ∀ q k, pc k q = InitiatorLockAction → al k (cur k q) = false → En q k
  enWait : ∀ q k c, pc k q = InitiatorWaitForQuiescence → todo k q c = true →
    (act k c = false ∨ up k c ≠ wp k q) → En q k
  enExit : ∀ q k, pc k q = InitiatorWaitForQuiescence → (∀ c, todo k q c = false) → En q k
  sfBoot : ∀ q k, (∀ j, ∃ j', pc (k + j + j') q = Boot ∧ ∃ m, pl (k + j + j') m = false) →
    ∃ j, pc (k + j + 1) q = MainCheck
  sfLockPmap : ∀ q k, (∀ j, ∃ j', pc (k + j + j') q = InitiatorLockPmap ∧
      pl (k + j + j') (wp (k + j + j') q) = false) → ∃ j, pc (k + j + 1) q = InitiatorForSend
  sfRespLock : ∀ q k, (∀ j, ∃ j', pc (k + j + j') q = ResponderLockAction ∧
      pl (k + j + j') (up (k + j + j') q) = false) → ∃ j, pc (k + j + 1) q = ResponderRefreshTlb
  invAct : ∀ k p, act k p = true ↔ ¬ tlbInactive (pc k p)
  invAL : ∀ k c, al k c = true ↔ ((pc k c = ResponderRefreshTlb ∨ pc k c = ResponderClearActionNeeded ∨
      pc k c = ResponderUnlockAction) ∨ ∃ q, (pc k q = InitiatorSetActionNeeded ∨
      pc k q = InitiatorUnlockAction) ∧ cur k q = c)
  invPL : ∀ k m, pl k m = true ↔ ∃ p, tlbLR (pc k p) ∧ wp k p = m
  invPLU : ∀ k p q, tlbLR (pc k p) → tlbLR (pc k q) → wp k p = wp k q → p = q
  invMatch : ∀ k q, (pc k q = InitiatorLockAction ∨ pc k q = InitiatorSetActionNeeded ∨
      pc k q = InitiatorUnlockAction ∨ pc k q = InitiatorInterrupt) → up k (cur k q) = wp k q
  invTodo : ∀ k q c, todo k q c = true → pc k c ≠ Boot
  invPh2n : ∀ k q p, pc k q = InitiatorWaitForQuiescence → p ≠ q → pc k p ≠ Boot →
    up k p = wp k q → an k p = true
  invPh2pc : ∀ k q p, pc k q = InitiatorWaitForQuiescence → p ≠ q → pc k p ≠ Boot →
    up k p = wp k q → ¬ (pc k p = Boot ∨ pc k p = ResponderRefreshTlb ∨
      pc k p = ResponderClearActionNeeded ∨ pc k p = ResponderUnlockAction)
  invPh2w : ∀ k q p, pc k q = InitiatorWaitForQuiescence → p ≠ q → pc k p ≠ Boot →
    up k p = wp k q → (intr k p = true ∨ (pc k p = ResponderCheck ∨ pc k p = ResponderDeactivate ∨
      pc k p = ResponderLockAction ∨ pc k p = ResponderReactivate))
  init : ∀ p, pc 0 p = Boot

theorem tlb_frame {P M L : Type} [pcLabel_EnumClass L] {pc : ℕ → P → L} {up wp : ℕ → P → M}
    {cur : ℕ → P → P} {todo : ℕ → P → P → Bool} {an intr al : ℕ → P → Bool}
    {pl : ℕ → M → Bool} {a : P} {k : ℕ}
    (h : tlbStep pc up wp cur todo an intr al pl a k) (x : P) (hx : x ≠ a) :
    pc (k+1) x = pc k x ∧ up (k+1) x = up k x ∧ wp (k+1) x = wp k x ∧
    cur (k+1) x = cur k x ∧ ∀ y, todo (k+1) x y = todo k x y := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind
end

-- lemma module tlb_eff
section
section TlbEff
variable {P M L : Type} [pcLabel_EnumClass L] {pc : ℕ → P → L} {up wp : ℕ → P → M}
  {cur : ℕ → P → P} {todo : ℕ → P → P → Bool} {an intr al : ℕ → P → Bool}
  {pl : ℕ → M → Bool} {q : P} {k : ℕ}

theorem tlb_eff_Boot (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = Boot) :
    pc (k+1) q = MainCheck ∧ wp (k+1) q = wp k q ∧ cur (k+1) q = cur k q ∧ (∀ y, todo (k+1) q y = todo k q y) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_MainCheck (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = MainCheck) :
    pc (k+1) q = MainChoose ∧ up (k+1) q = up k q ∧ wp (k+1) q = wp k q ∧ cur (k+1) q = cur k q ∧ (∀ y, todo (k+1) q y = todo k q y) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_MainChoose (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = MainChoose) :
    (pc (k+1) q = InitiatorDeactivate ∨ pc (k+1) q = MainHandleInterrupt) ∧ up (k+1) q = up k q ∧ wp (k+1) q = wp k q ∧ cur (k+1) q = cur k q ∧ (∀ y, todo (k+1) q y = todo k q y) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_MHI (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = MainHandleInterrupt) :
    (intr k q = true → pc (k+1) q = ResponderCheck) ∧ (intr k q = false → pc (k+1) q = MainCheck) ∧ up (k+1) q = up k q ∧ wp (k+1) q = wp k q ∧ cur (k+1) q = cur k q ∧ (∀ y, todo (k+1) q y = todo k q y) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_InitDeact (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = InitiatorDeactivate) :
    pc (k+1) q = InitiatorLockPmap ∧ up (k+1) q = up k q ∧ cur (k+1) q = cur k q ∧ (∀ y, todo (k+1) q y = todo k q y) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_LockPmap (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = InitiatorLockPmap) :
    pc (k+1) q = InitiatorForSend ∧ up (k+1) q = up k q ∧ wp (k+1) q = wp k q ∧ cur (k+1) q = cur k q := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_ForSend (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = InitiatorForSend) :
    up (k+1) q = up k q ∧ wp (k+1) q = wp k q ∧ ((∃ c, todo k q c = true ∧ pc (k+1) q = InitiatorCheckCpuPmap ∧ todo (k+1) q c = false ∧ ∀ y, y ≠ c → todo (k+1) q y = todo k q y) ∨ pc (k+1) q = InitiatorWaitForQuiescence) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_CheckCpu (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = InitiatorCheckCpuPmap) :
    (pc (k+1) q = InitiatorLockAction ∨ pc (k+1) q = InitiatorForSend) ∧ up (k+1) q = up k q ∧ wp (k+1) q = wp k q ∧ cur (k+1) q = cur k q ∧ (∀ y, todo (k+1) q y = todo k q y) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_LockAction (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = InitiatorLockAction) :
    pc (k+1) q = InitiatorSetActionNeeded ∧ al k (cur k q) = false ∧ up (k+1) q = up k q ∧ wp (k+1) q = wp k q ∧ cur (k+1) q = cur k q ∧ (∀ y, todo (k+1) q y = todo k q y) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_SetAN (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = InitiatorSetActionNeeded) :
    pc (k+1) q = InitiatorUnlockAction ∧ up (k+1) q = up k q ∧ wp (k+1) q = wp k q ∧ cur (k+1) q = cur k q ∧ (∀ y, todo (k+1) q y = todo k q y) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_UnlockAction (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = InitiatorUnlockAction) :
    pc (k+1) q = InitiatorInterrupt ∧ up (k+1) q = up k q ∧ wp (k+1) q = wp k q ∧ cur (k+1) q = cur k q ∧ (∀ y, todo (k+1) q y = todo k q y) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_Interrupt (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = InitiatorInterrupt) :
    pc (k+1) q = InitiatorForSend ∧ up (k+1) q = up k q ∧ wp (k+1) q = wp k q ∧ cur (k+1) q = cur k q ∧ (∀ y, todo (k+1) q y = todo k q y) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_WFQ (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = InitiatorWaitForQuiescence) :
    up (k+1) q = up k q ∧ wp (k+1) q = wp k q ∧ cur (k+1) q = cur k q ∧ ((∃ c, todo k q c = true ∧ pc (k+1) q = InitiatorWaitForQuiescence ∧ todo (k+1) q c = false ∧ ∀ y, y ≠ c → todo (k+1) q y = todo k q y) ∨ (pc (k+1) q = InitiatorUpdateEntry ∧ ∀ y, todo (k+1) q y = todo k q y)) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_UpdateEntry (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = InitiatorUpdateEntry) :
    pc (k+1) q = InitiatorMaybeRefreshOwnTlb ∧ up (k+1) q = up k q ∧ wp (k+1) q = wp k q ∧ cur (k+1) q = cur k q ∧ (∀ y, todo (k+1) q y = todo k q y) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_MaybeRefresh (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = InitiatorMaybeRefreshOwnTlb) :
    pc (k+1) q = InitiatorUnlockPmap ∧ up (k+1) q = up k q ∧ wp (k+1) q = wp k q ∧ cur (k+1) q = cur k q ∧ (∀ y, todo (k+1) q y = todo k q y) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_UnlockPmap (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = InitiatorUnlockPmap) :
    pc (k+1) q = InitiatorReactivate ∧ up (k+1) q = up k q ∧ wp (k+1) q = wp k q ∧ cur (k+1) q = cur k q ∧ (∀ y, todo (k+1) q y = todo k q y) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_Reactivate (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = InitiatorReactivate) :
    pc (k+1) q = MainHandleInterrupt ∧ up (k+1) q = up k q ∧ wp (k+1) q = wp k q ∧ cur (k+1) q = cur k q ∧ (∀ y, todo (k+1) q y = todo k q y) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_RespCheck (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = ResponderCheck) :
    (an k q = true → pc (k+1) q = ResponderDeactivate) ∧ (an k q = false → pc (k+1) q = MainCheck) ∧ up (k+1) q = up k q ∧ wp (k+1) q = wp k q ∧ cur (k+1) q = cur k q ∧ (∀ y, todo (k+1) q y = todo k q y) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_RespDeact (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = ResponderDeactivate) :
    pc (k+1) q = ResponderLockAction ∧ up (k+1) q = up k q ∧ wp (k+1) q = wp k q ∧ cur (k+1) q = cur k q ∧ (∀ y, todo (k+1) q y = todo k q y) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_RespLock (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = ResponderLockAction) :
    pc (k+1) q = ResponderRefreshTlb ∧ pl k (up k q) = false ∧ up (k+1) q = up k q ∧ wp (k+1) q = wp k q ∧ cur (k+1) q = cur k q ∧ (∀ y, todo (k+1) q y = todo k q y) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_RespRefresh (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = ResponderRefreshTlb) :
    pc (k+1) q = ResponderClearActionNeeded ∧ up (k+1) q = up k q ∧ wp (k+1) q = wp k q ∧ cur (k+1) q = cur k q ∧ (∀ y, todo (k+1) q y = todo k q y) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_RespClear (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = ResponderClearActionNeeded) :
    pc (k+1) q = ResponderUnlockAction ∧ up (k+1) q = up k q ∧ wp (k+1) q = wp k q ∧ cur (k+1) q = cur k q ∧ (∀ y, todo (k+1) q y = todo k q y) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_RespUnlock (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = ResponderUnlockAction) :
    pc (k+1) q = ResponderReactivate ∧ up (k+1) q = up k q ∧ wp (k+1) q = wp k q ∧ cur (k+1) q = cur k q ∧ (∀ y, todo (k+1) q y = todo k q y) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_eff_RespReact (h : tlbStep pc up wp cur todo an intr al pl q k) (hx : pc k q = ResponderReactivate) :
    pc (k+1) q = ResponderCheck ∧ up (k+1) q = up k q ∧ wp (k+1) q = wp k q ∧ cur (k+1) q = cur k q ∧ (∀ y, todo (k+1) q y = todo k q y) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

end TlbEff
end

-- lemma module tlb_core1
section
section TlbCore1
variable {P M L : Type} [pcLabel_EnumClass L] {pc : ℕ → P → L} {up wp : ℕ → P → M}
  {cur : ℕ → P → P} {todo : ℕ → P → P → Bool} {an intr act al : ℕ → P → Bool}
  {pl : ℕ → M → Bool} {By En : P → ℕ → Prop}

theorem tlb_not_R3 {q : P} {k : ℕ} (h : tlbStep pc up wp cur todo an intr al pl q k)
    (h1 : pc k q ≠ ResponderLockAction)
    (h2 : ¬ (pc k q = ResponderRefreshTlb ∨ pc k q = ResponderClearActionNeeded ∨
      pc k q = ResponderUnlockAction)) :
    ¬ (pc (k+1) q = ResponderRefreshTlb ∨ pc (k+1) q = ResponderClearActionNeeded ∨
      pc (k+1) q = ResponderUnlockAction) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_up_same {q : P} {k : ℕ} (h : tlbStep pc up wp cur todo an intr al pl q k)
    (hx : pc k q ≠ Boot) : up (k+1) q = up k q := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_wp_same {q : P} {k : ℕ} (h : tlbStep pc up wp cur todo an intr al pl q k)
    (hx : pc k q ≠ InitiatorDeactivate) : wp (k+1) q = wp k q := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind

theorem tlb_wf (H : TlbHyps pc up wp cur todo an intr act al pl By En) (q : P) (A B : ℕ → Prop)
    (hother : ∀ k a, A k → a ≠ q → tlbStep pc up wp cur todo an intr al pl a k → A (k+1) ∨ B (k+1))
    (hown : ∀ k, A k → tlbStep pc up wp cur todo an intr al pl q k → B (k+1))
    (hen : ∀ k, A k → En q k) : ∀ k, A k → ∃ j, B (k + j) := by
  apply tlb_wf1_gen (En := En q) (By := By q) (H.wf q)
  · intro k hA
    obtain ⟨a, ha⟩ := H.step k
    by_cases haq : a = q
    · subst haq; exact Or.inr (hown k hA ha)
    · exact hother k a hA haq ha
  · intro k hA hBy; exact hown k hA (H.byStep q k hBy)
  · exact hen

theorem tlb_wf_ev (H : TlbHyps pc up wp cur todo an intr act al pl By En) (q : P) (A B : ℕ → Prop)
    (hother : ∀ k a, A k → a ≠ q → tlbStep pc up wp cur todo an intr al pl a k → A (k+1) ∨ B (k+1))
    (hown : ∀ k, A k → tlbStep pc up wp cur todo an intr al pl q k → B (k+1))
    (hen : ∀ k, (∀ j, A (k + j)) → ∃ k', ∀ j, En q (k + k' + j)) : ∀ k, A k → ∃ j, B (k + j) := by
  apply tlb_wf1_ev (En := En q) (By := By q) (H.wf q)
  · intro k hA
    obtain ⟨a, ha⟩ := H.step k
    by_cases haq : a = q
    · subst haq; exact Or.inr (hown k hA ha)
    · exact hother k a hA haq ha
  · intro k hA hBy; exact hown k hA (H.byStep q k hBy)
  · exact hen

theorem tlb_fin (H : TlbHyps pc up wp cur todo an intr act al pl By En) :
    ∀ k, ∃ Ls : List P, ∀ c, pc k c ≠ Boot → c ∈ Ls := by
  intro k
  induction k with
  | zero => exact ⟨[], fun c hc => absurd (H.init c) hc⟩
  | succ n ih =>
    obtain ⟨Ls, hLs⟩ := ih
    obtain ⟨a, ha⟩ := H.step n
    refine ⟨a :: Ls, fun c hc => ?_⟩
    by_cases hca : c = a
    · subst hca; simp
    · have h1 := (tlb_frame ha c hca).1
      have : c ∈ Ls := hLs c (by rw [← h1]; exact hc)
      simp [this]

theorem tlb_up_stable (H : TlbHyps pc up wp cur todo an intr act al pl By En) (c : P) :
    ∀ k, pc k c ≠ Boot → up (k+1) c = up k c := by
  intro k hk
  obtain ⟨a, ha⟩ := H.step k
  by_cases hca : c = a
  · subst hca; exact tlb_up_same ha hk
  · exact (tlb_frame ha c hca).2.1

theorem tlb_wp_stable (H : TlbHyps pc up wp cur todo an intr act al pl By En) (q : P) :
    ∀ k, pc k q ≠ InitiatorDeactivate → wp (k+1) q = wp k q := by
  intro k hk
  obtain ⟨a, ha⟩ := H.step k
  by_cases hqa : q = a
  · subst hqa; exact tlb_wp_same ha hk
  · exact (tlb_frame ha q hqa).2.2.1

theorem tlb_move (H : TlbHyps pc up wp cur todo an intr act al pl By En) (q : P) (X : L)
    (S : L → Prop) (T : P → Bool) (W : M)
    (hen : ∀ k, pc k q = X → En q k)
    (hst : ∀ k, pc k q = X → tlbStep pc up wp cur todo an intr al pl q k →
       S (pc (k+1) q) ∧ (∀ y, todo (k+1) q y = todo k q y) ∧ wp (k+1) q = wp k q) :
    ∀ k, pc k q = X → (∀ y, todo k q y = T y) → wp k q = W →
      ∃ j, S (pc (k+j) q) ∧ (∀ y, todo (k+j) q y = T y) ∧ wp (k+j) q = W := by
  intro k h1 h2 h3
  refine tlb_wf H q (fun k => pc k q = X ∧ (∀ y, todo k q y = T y) ∧ wp k q = W)
    (fun k => S (pc k q) ∧ (∀ y, todo k q y = T y) ∧ wp k q = W) ?_ ?_ ?_ k ⟨h1, h2, h3⟩
  · intro k a ⟨hA1, hA2, hA3⟩ haq ha
    obtain ⟨f1, -, f3, -, f5⟩ := tlb_frame ha q (Ne.symm haq)
    exact Or.inl ⟨by rw [f1]; exact hA1, fun y => by rw [f5]; exact hA2 y, by rw [f3]; exact hA3⟩
  · intro k ⟨hA1, hA2, hA3⟩ hs
    obtain ⟨s1, s2, s3⟩ := hst k hA1 hs
    exact ⟨s1, fun y => by rw [s2]; exact hA2 y, by rw [s3]; exact hA3⟩
  · intro k ⟨hA1, _, _⟩; exact hen k hA1

theorem tlb_move0 (H : TlbHyps pc up wp cur todo an intr act al pl By En) (q : P) (X : L)
    (S : L → Prop)
    (hen : ∀ k, pc k q = X → En q k)
    (hst : ∀ k, pc k q = X → tlbStep pc up wp cur todo an intr al pl q k → S (pc (k+1) q)) :
    ∀ k, pc k q = X → ∃ j, S (pc (k+j) q) := by
  intro k h1
  refine tlb_wf H q (fun k => pc k q = X) (fun k => S (pc k q)) ?_ ?_ ?_ k h1
  · intro k a hA haq ha
    left; rw [(tlb_frame ha q (Ne.symm haq)).1]; exact hA
  · intro k hA hs; exact hst k hA hs
  · exact hen

end TlbCore1
end

-- lemma module tlb_core2
section
section TlbCore2
variable {P M L : Type} [DecidableEq P] [pcLabel_EnumClass L] {pc : ℕ → P → L} {up wp : ℕ → P → M}
  {cur : ℕ → P → P} {todo : ℕ → P → P → Bool} {an intr act al : ℕ → P → Bool}
  {pl : ℕ → M → Bool} {By En : P → ℕ → Prop}

theorem tlb_la_free (H : TlbHyps pc up wp cur todo an intr act al pl By En) (q cpu : P)
    (T : P → Bool) (W : M) :
    ∀ k, (pc k q = InitiatorLockAction ∧ cur k q = cpu ∧ (∀ y, todo k q y = T y) ∧ wp k q = W ∧
      ¬ (pc k cpu = ResponderRefreshTlb ∨ pc k cpu = ResponderClearActionNeeded ∨
        pc k cpu = ResponderUnlockAction)) →
    ∃ j, pc (k+j) q = InitiatorSetActionNeeded ∧ (∀ y, todo (k+j) q y = T y) ∧ wp (k+j) q = W := by
  intro k hk
  refine tlb_wf H q
    (fun k => pc k q = InitiatorLockAction ∧ cur k q = cpu ∧ (∀ y, todo k q y = T y) ∧ wp k q = W ∧
      ¬ (pc k cpu = ResponderRefreshTlb ∨ pc k cpu = ResponderClearActionNeeded ∨
        pc k cpu = ResponderUnlockAction))
    (fun k => pc k q = InitiatorSetActionNeeded ∧ (∀ y, todo k q y = T y) ∧ wp k q = W)
    ?_ ?_ ?_ k hk
  · intro k a ⟨hA1, hA2, hA3, hA4, hA5⟩ haq ha
    left
    obtain ⟨f1, -, f3, f4, f5⟩ := tlb_frame ha q (Ne.symm haq)
    refine ⟨by rw [f1]; exact hA1, by rw [f4]; exact hA2, fun y => by rw [f5]; exact hA3 y,
      by rw [f3]; exact hA4, ?_⟩
    by_cases hac : cpu = a
    · rw [← hac] at ha
      have hpl : pl k (up k cpu) = true := by
        have hm := H.invMatch k q (Or.inl hA1)
        rw [hA2] at hm
        rw [hm]
        exact (H.invPL k (wp k q)).2 ⟨q, by simp [tlbLR, hA1], rfl⟩
      by_cases hrl : pc k cpu = ResponderLockAction
      · have h2 := (tlb_eff_RespLock ha hrl).2.1
        rw [hpl] at h2; simp at h2
      · exact tlb_not_R3 ha hrl hA5
    · rw [(tlb_frame ha cpu hac).1]; exact hA5
  · intro k ⟨hA1, hA2, hA3, hA4, hA5⟩ hs
    obtain ⟨e1, -, -, e4, -, e6⟩ := tlb_eff_LockAction hs hA1
    exact ⟨e1, fun y => by rw [e6]; exact hA3 y, by rw [e4]; exact hA4⟩
  · intro k ⟨hA1, hA2, hA3, hA4, hA5⟩
    apply H.enLockAction q k hA1
    cases hal : al k (cur k q) with
    | false => rfl
    | true =>
      exfalso
      rcases (H.invAL k _).1 hal with hr | ⟨q', hq'1, hq'2⟩
      · rw [hA2] at hr; exact hA5 hr
      · have m1 := H.invMatch k q' (by rcases hq'1 with h | h <;> simp [h])
        have m2 := H.invMatch k q (Or.inl hA1)
        rw [hq'2] at m1
        have hq : q' = q := H.invPLU k q' q (by rcases hq'1 with h | h <;> simp [tlbLR, h])
          (by simp [tlbLR, hA1]) (m1.symm.trans m2)
        rw [hq] at hq'1
        rcases hq'1 with h | h <;> grind

theorem tlb_la_resp (H : TlbHyps pc up wp cur todo an intr act al pl By En) (q cpu : P)
    (T : P → Bool) (W : M) (R R' : L)
    (hR3 : R = ResponderRefreshTlb ∨ R = ResponderClearActionNeeded ∨ R = ResponderUnlockAction)
    (hen : tlbUncond R)
    (hst : ∀ k, pc k cpu = R → tlbStep pc up wp cur todo an intr al pl cpu k → pc (k+1) cpu = R') :
    ∀ k, (pc k q = InitiatorLockAction ∧ cur k q = cpu ∧ (∀ y, todo k q y = T y) ∧ wp k q = W ∧
        pc k cpu = R) →
      ∃ j, (pc (k+j) q = InitiatorLockAction ∧ cur (k+j) q = cpu ∧ (∀ y, todo (k+j) q y = T y) ∧
        wp (k+j) q = W ∧ pc (k+j) cpu = R') := by
  intro k hk
  refine tlb_wf H cpu
    (fun k => pc k q = InitiatorLockAction ∧ cur k q = cpu ∧ (∀ y, todo k q y = T y) ∧ wp k q = W ∧
        pc k cpu = R)
    (fun k => pc k q = InitiatorLockAction ∧ cur k q = cpu ∧ (∀ y, todo k q y = T y) ∧
        wp k q = W ∧ pc k cpu = R')
    ?_ ?_ ?_ k hk
  · intro k a ⟨hA1, hA2, hA3, hA4, hA5⟩ hac ha
    left
    have hqa : q ≠ a := by
      intro hqa
      rw [← hqa] at ha
      have h2 := (tlb_eff_LockAction ha hA1).2.1
      have h3 : al k (cur k q) = true := by
        rw [hA2]; exact (H.invAL k cpu).2 (Or.inl (by rw [hA5]; exact hR3))
      rw [h3] at h2; simp at h2
    obtain ⟨f1, -, f3, f4, f5⟩ := tlb_frame ha q hqa
    refine ⟨by rw [f1]; exact hA1, by rw [f4]; exact hA2, fun y => by rw [f5]; exact hA3 y,
      by rw [f3]; exact hA4, ?_⟩
    rw [(tlb_frame ha cpu (Ne.symm hac)).1]; exact hA5
  · intro k ⟨hA1, hA2, hA3, hA4, hA5⟩ hs
    have hqc : q ≠ cpu := by
      intro h; rw [h] at hA1
      rcases hR3 with h' | h' | h' <;> grind
    obtain ⟨f1, -, f3, f4, f5⟩ := tlb_frame hs q hqc
    exact ⟨by rw [f1]; exact hA1, by rw [f4]; exact hA2, fun y => by rw [f5]; exact hA3 y,
      by rw [f3]; exact hA4, hst k hA5 hs⟩
  · intro k ⟨_, _, _, _, hA5⟩
    exact H.enUncond cpu k (by rw [hA5]; exact hen)

theorem tlb_lockaction (H : TlbHyps pc up wp cur todo an intr act al pl By En) (q : P)
    (T : P → Bool) (W : M) :
    ∀ k, pc k q = InitiatorLockAction → (∀ y, todo k q y = T y) → wp k q = W →
      ∃ j, pc (k+j) q = InitiatorSetActionNeeded ∧ (∀ y, todo (k+j) q y = T y) ∧ wp (k+j) q = W := by
  intro k h1 h2 h3
  obtain ⟨cpu, hcpu⟩ : ∃ cpu, cur k q = cpu := ⟨_, rfl⟩
  have free := tlb_la_free H q cpu T W
  have s3 := tlb_la_resp H q cpu T W ResponderUnlockAction ResponderReactivate (by simp)
    (by simp [tlbUncond]) (fun k hk hs => (tlb_eff_RespUnlock hs hk).1)
  have s2 := tlb_la_resp H q cpu T W ResponderClearActionNeeded ResponderUnlockAction (by simp)
    (by simp [tlbUncond]) (fun k hk hs => (tlb_eff_RespClear hs hk).1)
  have s1 := tlb_la_resp H q cpu T W ResponderRefreshTlb ResponderClearActionNeeded (by simp)
    (by simp [tlbUncond]) (fun k hk hs => (tlb_eff_RespRefresh hs hk).1)
  have fromUnlock : ∀ k, pc k q = InitiatorLockAction → cur k q = cpu → (∀ y, todo k q y = T y) →
      wp k q = W → pc k cpu = ResponderUnlockAction →
      ∃ j, pc (k+j) q = InitiatorSetActionNeeded ∧ (∀ y, todo (k+j) q y = T y) ∧ wp (k+j) q = W := by
    intro k a1 a2 a3 a4 a5
    obtain ⟨j1, b1, b2, b3, b4, b5⟩ := s3 k ⟨a1, a2, a3, a4, a5⟩
    obtain ⟨j2, c1, c2, c3⟩ := free (k + j1) ⟨b1, b2, b3, b4, by rw [b5]; grind⟩
    exact ⟨j1 + j2, by rw [← Nat.add_assoc]; exact c1, by rw [← Nat.add_assoc]; exact c2,
      by rw [← Nat.add_assoc]; exact c3⟩
  have fromClear : ∀ k, pc k q = InitiatorLockAction → cur k q = cpu → (∀ y, todo k q y = T y) →
      wp k q = W → pc k cpu = ResponderClearActionNeeded →
      ∃ j, pc (k+j) q = InitiatorSetActionNeeded ∧ (∀ y, todo (k+j) q y = T y) ∧ wp (k+j) q = W := by
    intro k a1 a2 a3 a4 a5
    obtain ⟨j1, b1, b2, b3, b4, b5⟩ := s2 k ⟨a1, a2, a3, a4, a5⟩
    obtain ⟨j2, c1, c2, c3⟩ := fromUnlock (k + j1) b1 b2 b3 b4 b5
    exact ⟨j1 + j2, by rw [← Nat.add_assoc]; exact c1, by rw [← Nat.add_assoc]; exact c2,
      by rw [← Nat.add_assoc]; exact c3⟩
  have fromRefresh : ∀ k, pc k q = InitiatorLockAction → cur k q = cpu → (∀ y, todo k q y = T y) →
      wp k q = W → pc k cpu = ResponderRefreshTlb →
      ∃ j, pc (k+j) q = InitiatorSetActionNeeded ∧ (∀ y, todo (k+j) q y = T y) ∧ wp (k+j) q = W := by
    intro k a1 a2 a3 a4 a5
    obtain ⟨j1, b1, b2, b3, b4, b5⟩ := s1 k ⟨a1, a2, a3, a4, a5⟩
    obtain ⟨j2, c1, c2, c3⟩ := fromClear (k + j1) b1 b2 b3 b4 b5
    exact ⟨j1 + j2, by rw [← Nat.add_assoc]; exact c1, by rw [← Nat.add_assoc]; exact c2,
      by rw [← Nat.add_assoc]; exact c3⟩
  by_cases hr : pc k cpu = ResponderRefreshTlb
  · exact fromRefresh k h1 hcpu h2 h3 hr
  by_cases hc : pc k cpu = ResponderClearActionNeeded
  · exact fromClear k h1 hcpu h2 h3 hc
  by_cases hu : pc k cpu = ResponderUnlockAction
  · exact fromUnlock k h1 hcpu h2 h3 hu
  · exact free k ⟨h1, hcpu, h2, h3, by grind⟩

theorem tlb_body (H : TlbHyps pc up wp cur todo an intr act al pl By En) (q : P)
    (T : P → Bool) (W : M) :
    ∀ k, (pc k q = InitiatorCheckCpuPmap ∨ pc k q = InitiatorLockAction ∨
      pc k q = InitiatorSetActionNeeded ∨ pc k q = InitiatorUnlockAction ∨
      pc k q = InitiatorInterrupt) → (∀ y, todo k q y = T y) → wp k q = W →
      ∃ j, pc (k+j) q = InitiatorForSend ∧ (∀ y, todo (k+j) q y = T y) ∧ wp (k+j) q = W := by
  have fromInt : ∀ k, pc k q = InitiatorInterrupt → (∀ y, todo k q y = T y) → wp k q = W →
      ∃ j, pc (k+j) q = InitiatorForSend ∧ (∀ y, todo (k+j) q y = T y) ∧ wp (k+j) q = W :=
    tlb_move H q InitiatorInterrupt (fun x => x = InitiatorForSend) T W
      (fun k hx => H.enUncond q k (by rw [hx]; simp [tlbUncond]))
      (fun k hx hs => let e := tlb_eff_Interrupt hs hx; ⟨e.1, e.2.2.2.2, e.2.2.1⟩)
  have fromUA : ∀ k, pc k q = InitiatorUnlockAction → (∀ y, todo k q y = T y) → wp k q = W →
      ∃ j, pc (k+j) q = InitiatorForSend ∧ (∀ y, todo (k+j) q y = T y) ∧ wp (k+j) q = W := by
    intro k a1 a2 a3
    obtain ⟨j1, b1, b2, b3⟩ := tlb_move H q InitiatorUnlockAction (fun x => x = InitiatorInterrupt) T W
      (fun k hx => H.enUncond q k (by rw [hx]; simp [tlbUncond]))
      (fun k hx hs => let e := tlb_eff_UnlockAction hs hx; ⟨e.1, e.2.2.2.2, e.2.2.1⟩) k a1 a2 a3
    obtain ⟨j2, c1, c2, c3⟩ := fromInt (k + j1) b1 b2 b3
    exact ⟨j1 + j2, by rw [← Nat.add_assoc]; exact c1, by rw [← Nat.add_assoc]; exact c2,
      by rw [← Nat.add_assoc]; exact c3⟩
  have fromSAN : ∀ k, pc k q = InitiatorSetActionNeeded → (∀ y, todo k q y = T y) → wp k q = W →
      ∃ j, pc (k+j) q = InitiatorForSend ∧ (∀ y, todo (k+j) q y = T y) ∧ wp (k+j) q = W := by
    intro k a1 a2 a3
    obtain ⟨j1, b1, b2, b3⟩ := tlb_move H q InitiatorSetActionNeeded (fun x => x = InitiatorUnlockAction) T W
      (fun k hx => H.enUncond q k (by rw [hx]; simp [tlbUncond]))
      (fun k hx hs => let e := tlb_eff_SetAN hs hx; ⟨e.1, e.2.2.2.2, e.2.2.1⟩) k a1 a2 a3
    obtain ⟨j2, c1, c2, c3⟩ := fromUA (k + j1) b1 b2 b3
    exact ⟨j1 + j2, by rw [← Nat.add_assoc]; exact c1, by rw [← Nat.add_assoc]; exact c2,
      by rw [← Nat.add_assoc]; exact c3⟩
  have fromLA : ∀ k, pc k q = InitiatorLockAction → (∀ y, todo k q y = T y) → wp k q = W →
      ∃ j, pc (k+j) q = InitiatorForSend ∧ (∀ y, todo (k+j) q y = T y) ∧ wp (k+j) q = W := by
    intro k a1 a2 a3
    obtain ⟨j1, b1, b2, b3⟩ := tlb_lockaction H q T W k a1 a2 a3
    obtain ⟨j2, c1, c2, c3⟩ := fromSAN (k + j1) b1 b2 b3
    exact ⟨j1 + j2, by rw [← Nat.add_assoc]; exact c1, by rw [← Nat.add_assoc]; exact c2,
      by rw [← Nat.add_assoc]; exact c3⟩
  have fromCC : ∀ k, pc k q = InitiatorCheckCpuPmap → (∀ y, todo k q y = T y) → wp k q = W →
      ∃ j, pc (k+j) q = InitiatorForSend ∧ (∀ y, todo (k+j) q y = T y) ∧ wp (k+j) q = W := by
    intro k a1 a2 a3
    obtain ⟨j1, b1, b2, b3⟩ := tlb_move H q InitiatorCheckCpuPmap
      (fun x => x = InitiatorLockAction ∨ x = InitiatorForSend) T W
      (fun k hx => H.enUncond q k (by rw [hx]; simp [tlbUncond]))
      (fun k hx hs => let e := tlb_eff_CheckCpu hs hx; ⟨e.1, e.2.2.2.2, e.2.2.1⟩) k a1 a2 a3
    rcases b1 with b1 | b1
    · obtain ⟨j2, c1, c2, c3⟩ := fromLA (k + j1) b1 b2 b3
      exact ⟨j1 + j2, by rw [← Nat.add_assoc]; exact c1, by rw [← Nat.add_assoc]; exact c2,
        by rw [← Nat.add_assoc]; exact c3⟩
    · exact ⟨j1, b1, b2, b3⟩
  intro k hk h2 h3
  rcases hk with h | h | h | h | h
  · exact fromCC k h h2 h3
  · exact fromLA k h h2 h3
  · exact fromSAN k h h2 h3
  · exact fromUA k h h2 h3
  · exact fromInt k h h2 h3

theorem tlb_forsend (H : TlbHyps pc up wp cur todo an intr act al pl By En) (q : P)
    (T : P → Bool) (W : M) :
    ∀ k, pc k q = InitiatorForSend → (∀ y, todo k q y = T y) → wp k q = W →
      ∃ j, (pc (k+j) q = InitiatorWaitForQuiescence ∧ wp (k+j) q = W) ∨
        (pc (k+j) q = InitiatorCheckCpuPmap ∧ wp (k+j) q = W ∧
          (∀ y, todo (k+j) q y = true → T y = true) ∧ ∃ c0, T c0 = true ∧ todo (k+j) q c0 = false) := by
  intro k h1 h2 h3
  refine tlb_wf H q (fun k => pc k q = InitiatorForSend ∧ (∀ y, todo k q y = T y) ∧ wp k q = W)
    (fun k => (pc k q = InitiatorWaitForQuiescence ∧ wp k q = W) ∨
        (pc k q = InitiatorCheckCpuPmap ∧ wp k q = W ∧
          (∀ y, todo k q y = true → T y = true) ∧ ∃ c0, T c0 = true ∧ todo k q c0 = false))
    ?_ ?_ ?_ k ⟨h1, h2, h3⟩
  · intro k a ⟨hA1, hA2, hA3⟩ haq ha
    obtain ⟨f1, -, f3, -, f5⟩ := tlb_frame ha q (Ne.symm haq)
    exact Or.inl ⟨by rw [f1]; exact hA1, fun y => by rw [f5]; exact hA2 y, by rw [f3]; exact hA3⟩
  · intro k ⟨hA1, hA2, hA3⟩ hs
    obtain ⟨-, e2, e3⟩ := tlb_eff_ForSend hs hA1
    rcases e3 with ⟨c, hc1, hc2, hc3, hc4⟩ | e3
    · refine Or.inr ⟨hc2, by rw [e2]; exact hA3, fun y hy => ?_, c, by rw [← hA2 c]; exact hc1, hc3⟩
      by_cases hyc : y = c
      · rw [hyc, hc3] at hy; simp at hy
      · rw [hc4 y hyc, hA2 y] at hy; exact hy
    · exact Or.inl ⟨e3, by rw [e2]; exact hA3⟩
  · intro k ⟨hA1, _, _⟩
    exact H.enUncond q k (by rw [hA1]; simp [tlbUncond])

theorem tlb_loop (H : TlbHyps pc up wp cur todo an intr act al pl By En) (q : P) (W : M) :
    ∀ n k, (pc k q = InitiatorForSend ∨ pc k q = InitiatorCheckCpuPmap ∨
      pc k q = InitiatorLockAction ∨ pc k q = InitiatorSetActionNeeded ∨
      pc k q = InitiatorUnlockAction ∨ pc k q = InitiatorInterrupt) →
      wp k q = W → (∃ Ls : List P, Ls.length ≤ n ∧ ∀ c, todo k q c = true → c ∈ Ls) →
      ∃ j, pc (k+j) q = InitiatorWaitForQuiescence ∧ wp (k+j) q = W := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk hw ⟨Ls, hlen, hcov⟩
    have toFS : ∃ j, pc (k+j) q = InitiatorForSend ∧ (∀ y, todo (k+j) q y = todo k q y) ∧
        wp (k+j) q = W := by
      rcases hk with h | h
      · exact ⟨0, by simpa using h, fun y => by simp, by simpa using hw⟩
      · exact tlb_body H q (todo k q) W k h (fun y => rfl) hw
    obtain ⟨j1, hfs, ht1, hw1⟩ := toFS
    obtain ⟨j2, hres⟩ := tlb_forsend H q (todo k q) W (k + j1) hfs ht1 hw1
    rcases hres with ⟨hwfq, hw2⟩ | ⟨hcc, hw2, hsub, c0, hc0T, hc0⟩
    · exact ⟨j1 + j2, by rw [← Nat.add_assoc]; exact hwfq, by rw [← Nat.add_assoc]; exact hw2⟩
    · have hc0L : c0 ∈ Ls := hcov c0 hc0T
      have hlen' : (Ls.erase c0).length < n := by
        rw [List.length_erase_of_mem hc0L]
        have : 0 < Ls.length := List.length_pos_of_mem hc0L
        omega
      obtain ⟨j3, hj3a, hj3b⟩ := ih (Ls.erase c0).length hlen' (k + j1 + j2) (Or.inr (Or.inl hcc)) hw2
        ⟨Ls.erase c0, le_refl _, fun c hc => by
          have hT := hsub c hc
          have hne : c ≠ c0 := by
            intro h; rw [h] at hc; rw [hc] at hc0; simp at hc0
          exact (List.mem_erase_of_ne hne).2 (hcov c hT)⟩
      refine ⟨j1 + j2 + j3, ?_, ?_⟩
      · rw [show k + (j1 + j2 + j3) = k + j1 + j2 + j3 by omega]; exact hj3a
      · rw [show k + (j1 + j2 + j3) = k + j1 + j2 + j3 by omega]; exact hj3b

end TlbCore2
end

-- lemma module tlb_phi
section
def tlbPot {L : Type} [DecidableEq L] [pcLabel_EnumClass L] (x : L) : ℕ :=
  if x = ResponderLockAction then 0 else
  if x = ResponderDeactivate then 1 else
  if x = ResponderCheck then 2 else
  if x = ResponderReactivate then 3 else
  if x = MainHandleInterrupt then 3 else
  if x = InitiatorLockPmap then 4 else
  if x = InitiatorForSend then 4 else
  if x = InitiatorCheckCpuPmap then 4 else
  if x = InitiatorLockAction then 4 else
  if x = InitiatorSetActionNeeded then 4 else
  if x = InitiatorUnlockAction then 4 else
  if x = InitiatorInterrupt then 4 else
  if x = InitiatorWaitForQuiescence then 4 else
  if x = InitiatorUpdateEntry then 4 else
  if x = InitiatorMaybeRefreshOwnTlb then 4 else
  if x = InitiatorUnlockPmap then 4 else
  if x = InitiatorReactivate then 4 else
  if x = InitiatorDeactivate then 5 else
  if x = MainChoose then 6 else
  if x = MainCheck then 7 else
  8

section TlbPotLemmas
variable {L : Type} [DecidableEq L] [pcLabel_EnumClass L]

theorem tlbPot_v_Boot : tlbPot (Boot : L) = 8 := by
  unfold tlbPot
  rw [if_neg (show (Boot : L) ≠ ResponderLockAction by grind),
    if_neg (show (Boot : L) ≠ ResponderDeactivate by grind),
    if_neg (show (Boot : L) ≠ ResponderCheck by grind),
    if_neg (show (Boot : L) ≠ ResponderReactivate by grind),
    if_neg (show (Boot : L) ≠ MainHandleInterrupt by grind),
    if_neg (show (Boot : L) ≠ InitiatorLockPmap by grind),
    if_neg (show (Boot : L) ≠ InitiatorForSend by grind),
    if_neg (show (Boot : L) ≠ InitiatorCheckCpuPmap by grind),
    if_neg (show (Boot : L) ≠ InitiatorLockAction by grind),
    if_neg (show (Boot : L) ≠ InitiatorSetActionNeeded by grind),
    if_neg (show (Boot : L) ≠ InitiatorUnlockAction by grind),
    if_neg (show (Boot : L) ≠ InitiatorInterrupt by grind),
    if_neg (show (Boot : L) ≠ InitiatorWaitForQuiescence by grind),
    if_neg (show (Boot : L) ≠ InitiatorUpdateEntry by grind),
    if_neg (show (Boot : L) ≠ InitiatorMaybeRefreshOwnTlb by grind),
    if_neg (show (Boot : L) ≠ InitiatorUnlockPmap by grind),
    if_neg (show (Boot : L) ≠ InitiatorReactivate by grind),
    if_neg (show (Boot : L) ≠ InitiatorDeactivate by grind),
    if_neg (show (Boot : L) ≠ MainChoose by grind),
    if_neg (show (Boot : L) ≠ MainCheck by grind)]

theorem tlbPot_v_MainCheck : tlbPot (MainCheck : L) = 7 := by
  unfold tlbPot
  rw [if_neg (show (MainCheck : L) ≠ ResponderLockAction by grind),
    if_neg (show (MainCheck : L) ≠ ResponderDeactivate by grind),
    if_neg (show (MainCheck : L) ≠ ResponderCheck by grind),
    if_neg (show (MainCheck : L) ≠ ResponderReactivate by grind),
    if_neg (show (MainCheck : L) ≠ MainHandleInterrupt by grind),
    if_neg (show (MainCheck : L) ≠ InitiatorLockPmap by grind),
    if_neg (show (MainCheck : L) ≠ InitiatorForSend by grind),
    if_neg (show (MainCheck : L) ≠ InitiatorCheckCpuPmap by grind),
    if_neg (show (MainCheck : L) ≠ InitiatorLockAction by grind),
    if_neg (show (MainCheck : L) ≠ InitiatorSetActionNeeded by grind),
    if_neg (show (MainCheck : L) ≠ InitiatorUnlockAction by grind),
    if_neg (show (MainCheck : L) ≠ InitiatorInterrupt by grind),
    if_neg (show (MainCheck : L) ≠ InitiatorWaitForQuiescence by grind),
    if_neg (show (MainCheck : L) ≠ InitiatorUpdateEntry by grind),
    if_neg (show (MainCheck : L) ≠ InitiatorMaybeRefreshOwnTlb by grind),
    if_neg (show (MainCheck : L) ≠ InitiatorUnlockPmap by grind),
    if_neg (show (MainCheck : L) ≠ InitiatorReactivate by grind),
    if_neg (show (MainCheck : L) ≠ InitiatorDeactivate by grind),
    if_neg (show (MainCheck : L) ≠ MainChoose by grind),
    if_pos rfl]

theorem tlbPot_v_MainChoose : tlbPot (MainChoose : L) = 6 := by
  unfold tlbPot
  rw [if_neg (show (MainChoose : L) ≠ ResponderLockAction by grind),
    if_neg (show (MainChoose : L) ≠ ResponderDeactivate by grind),
    if_neg (show (MainChoose : L) ≠ ResponderCheck by grind),
    if_neg (show (MainChoose : L) ≠ ResponderReactivate by grind),
    if_neg (show (MainChoose : L) ≠ MainHandleInterrupt by grind),
    if_neg (show (MainChoose : L) ≠ InitiatorLockPmap by grind),
    if_neg (show (MainChoose : L) ≠ InitiatorForSend by grind),
    if_neg (show (MainChoose : L) ≠ InitiatorCheckCpuPmap by grind),
    if_neg (show (MainChoose : L) ≠ InitiatorLockAction by grind),
    if_neg (show (MainChoose : L) ≠ InitiatorSetActionNeeded by grind),
    if_neg (show (MainChoose : L) ≠ InitiatorUnlockAction by grind),
    if_neg (show (MainChoose : L) ≠ InitiatorInterrupt by grind),
    if_neg (show (MainChoose : L) ≠ InitiatorWaitForQuiescence by grind),
    if_neg (show (MainChoose : L) ≠ InitiatorUpdateEntry by grind),
    if_neg (show (MainChoose : L) ≠ InitiatorMaybeRefreshOwnTlb by grind),
    if_neg (show (MainChoose : L) ≠ InitiatorUnlockPmap by grind),
    if_neg (show (MainChoose : L) ≠ InitiatorReactivate by grind),
    if_neg (show (MainChoose : L) ≠ InitiatorDeactivate by grind),
    if_pos rfl]

theorem tlbPot_v_MainHandleInterrupt : tlbPot (MainHandleInterrupt : L) = 3 := by
  unfold tlbPot
  rw [if_neg (show (MainHandleInterrupt : L) ≠ ResponderLockAction by grind),
    if_neg (show (MainHandleInterrupt : L) ≠ ResponderDeactivate by grind),
    if_neg (show (MainHandleInterrupt : L) ≠ ResponderCheck by grind),
    if_neg (show (MainHandleInterrupt : L) ≠ ResponderReactivate by grind),
    if_pos rfl]

theorem tlbPot_v_InitiatorDeactivate : tlbPot (InitiatorDeactivate : L) = 5 := by
  unfold tlbPot
  rw [if_neg (show (InitiatorDeactivate : L) ≠ ResponderLockAction by grind),
    if_neg (show (InitiatorDeactivate : L) ≠ ResponderDeactivate by grind),
    if_neg (show (InitiatorDeactivate : L) ≠ ResponderCheck by grind),
    if_neg (show (InitiatorDeactivate : L) ≠ ResponderReactivate by grind),
    if_neg (show (InitiatorDeactivate : L) ≠ MainHandleInterrupt by grind),
    if_neg (show (InitiatorDeactivate : L) ≠ InitiatorLockPmap by grind),
    if_neg (show (InitiatorDeactivate : L) ≠ InitiatorForSend by grind),
    if_neg (show (InitiatorDeactivate : L) ≠ InitiatorCheckCpuPmap by grind),
    if_neg (show (InitiatorDeactivate : L) ≠ InitiatorLockAction by grind),
    if_neg (show (InitiatorDeactivate : L) ≠ InitiatorSetActionNeeded by grind),
    if_neg (show (InitiatorDeactivate : L) ≠ InitiatorUnlockAction by grind),
    if_neg (show (InitiatorDeactivate : L) ≠ InitiatorInterrupt by grind),
    if_neg (show (InitiatorDeactivate : L) ≠ InitiatorWaitForQuiescence by grind),
    if_neg (show (InitiatorDeactivate : L) ≠ InitiatorUpdateEntry by grind),
    if_neg (show (InitiatorDeactivate : L) ≠ InitiatorMaybeRefreshOwnTlb by grind),
    if_neg (show (InitiatorDeactivate : L) ≠ InitiatorUnlockPmap by grind),
    if_neg (show (InitiatorDeactivate : L) ≠ InitiatorReactivate by grind),
    if_pos rfl]

theorem tlbPot_v_InitiatorLockPmap : tlbPot (InitiatorLockPmap : L) = 4 := by
  unfold tlbPot
  rw [if_neg (show (InitiatorLockPmap : L) ≠ ResponderLockAction by grind),
    if_neg (show (InitiatorLockPmap : L) ≠ ResponderDeactivate by grind),
    if_neg (show (InitiatorLockPmap : L) ≠ ResponderCheck by grind),
    if_neg (show (InitiatorLockPmap : L) ≠ ResponderReactivate by grind),
    if_neg (show (InitiatorLockPmap : L) ≠ MainHandleInterrupt by grind),
    if_pos rfl]

theorem tlbPot_v_InitiatorForSend : tlbPot (InitiatorForSend : L) = 4 := by
  unfold tlbPot
  rw [if_neg (show (InitiatorForSend : L) ≠ ResponderLockAction by grind),
    if_neg (show (InitiatorForSend : L) ≠ ResponderDeactivate by grind),
    if_neg (show (InitiatorForSend : L) ≠ ResponderCheck by grind),
    if_neg (show (InitiatorForSend : L) ≠ ResponderReactivate by grind),
    if_neg (show (InitiatorForSend : L) ≠ MainHandleInterrupt by grind),
    if_neg (show (InitiatorForSend : L) ≠ InitiatorLockPmap by grind),
    if_pos rfl]

theorem tlbPot_v_InitiatorCheckCpuPmap : tlbPot (InitiatorCheckCpuPmap : L) = 4 := by
  unfold tlbPot
  rw [if_neg (show (InitiatorCheckCpuPmap : L) ≠ ResponderLockAction by grind),
    if_neg (show (InitiatorCheckCpuPmap : L) ≠ ResponderDeactivate by grind),
    if_neg (show (InitiatorCheckCpuPmap : L) ≠ ResponderCheck by grind),
    if_neg (show (InitiatorCheckCpuPmap : L) ≠ ResponderReactivate by grind),
    if_neg (show (InitiatorCheckCpuPmap : L) ≠ MainHandleInterrupt by grind),
    if_neg (show (InitiatorCheckCpuPmap : L) ≠ InitiatorLockPmap by grind),
    if_neg (show (InitiatorCheckCpuPmap : L) ≠ InitiatorForSend by grind),
    if_pos rfl]

theorem tlbPot_v_InitiatorLockAction : tlbPot (InitiatorLockAction : L) = 4 := by
  unfold tlbPot
  rw [if_neg (show (InitiatorLockAction : L) ≠ ResponderLockAction by grind),
    if_neg (show (InitiatorLockAction : L) ≠ ResponderDeactivate by grind),
    if_neg (show (InitiatorLockAction : L) ≠ ResponderCheck by grind),
    if_neg (show (InitiatorLockAction : L) ≠ ResponderReactivate by grind),
    if_neg (show (InitiatorLockAction : L) ≠ MainHandleInterrupt by grind),
    if_neg (show (InitiatorLockAction : L) ≠ InitiatorLockPmap by grind),
    if_neg (show (InitiatorLockAction : L) ≠ InitiatorForSend by grind),
    if_neg (show (InitiatorLockAction : L) ≠ InitiatorCheckCpuPmap by grind),
    if_pos rfl]

theorem tlbPot_v_InitiatorSetActionNeeded : tlbPot (InitiatorSetActionNeeded : L) = 4 := by
  unfold tlbPot
  rw [if_neg (show (InitiatorSetActionNeeded : L) ≠ ResponderLockAction by grind),
    if_neg (show (InitiatorSetActionNeeded : L) ≠ ResponderDeactivate by grind),
    if_neg (show (InitiatorSetActionNeeded : L) ≠ ResponderCheck by grind),
    if_neg (show (InitiatorSetActionNeeded : L) ≠ ResponderReactivate by grind),
    if_neg (show (InitiatorSetActionNeeded : L) ≠ MainHandleInterrupt by grind),
    if_neg (show (InitiatorSetActionNeeded : L) ≠ InitiatorLockPmap by grind),
    if_neg (show (InitiatorSetActionNeeded : L) ≠ InitiatorForSend by grind),
    if_neg (show (InitiatorSetActionNeeded : L) ≠ InitiatorCheckCpuPmap by grind),
    if_neg (show (InitiatorSetActionNeeded : L) ≠ InitiatorLockAction by grind),
    if_pos rfl]

theorem tlbPot_v_InitiatorUnlockAction : tlbPot (InitiatorUnlockAction : L) = 4 := by
  unfold tlbPot
  rw [if_neg (show (InitiatorUnlockAction : L) ≠ ResponderLockAction by grind),
    if_neg (show (InitiatorUnlockAction : L) ≠ ResponderDeactivate by grind),
    if_neg (show (InitiatorUnlockAction : L) ≠ ResponderCheck by grind),
    if_neg (show (InitiatorUnlockAction : L) ≠ ResponderReactivate by grind),
    if_neg (show (InitiatorUnlockAction : L) ≠ MainHandleInterrupt by grind),
    if_neg (show (InitiatorUnlockAction : L) ≠ InitiatorLockPmap by grind),
    if_neg (show (InitiatorUnlockAction : L) ≠ InitiatorForSend by grind),
    if_neg (show (InitiatorUnlockAction : L) ≠ InitiatorCheckCpuPmap by grind),
    if_neg (show (InitiatorUnlockAction : L) ≠ InitiatorLockAction by grind),
    if_neg (show (InitiatorUnlockAction : L) ≠ InitiatorSetActionNeeded by grind),
    if_pos rfl]

theorem tlbPot_v_InitiatorInterrupt : tlbPot (InitiatorInterrupt : L) = 4 := by
  unfold tlbPot
  rw [if_neg (show (InitiatorInterrupt : L) ≠ ResponderLockAction by grind),
    if_neg (show (InitiatorInterrupt : L) ≠ ResponderDeactivate by grind),
    if_neg (show (InitiatorInterrupt : L) ≠ ResponderCheck by grind),
    if_neg (show (InitiatorInterrupt : L) ≠ ResponderReactivate by grind),
    if_neg (show (InitiatorInterrupt : L) ≠ MainHandleInterrupt by grind),
    if_neg (show (InitiatorInterrupt : L) ≠ InitiatorLockPmap by grind),
    if_neg (show (InitiatorInterrupt : L) ≠ InitiatorForSend by grind),
    if_neg (show (InitiatorInterrupt : L) ≠ InitiatorCheckCpuPmap by grind),
    if_neg (show (InitiatorInterrupt : L) ≠ InitiatorLockAction by grind),
    if_neg (show (InitiatorInterrupt : L) ≠ InitiatorSetActionNeeded by grind),
    if_neg (show (InitiatorInterrupt : L) ≠ InitiatorUnlockAction by grind),
    if_pos rfl]

theorem tlbPot_v_InitiatorWaitForQuiescence : tlbPot (InitiatorWaitForQuiescence : L) = 4 := by
  unfold tlbPot
  rw [if_neg (show (InitiatorWaitForQuiescence : L) ≠ ResponderLockAction by grind),
    if_neg (show (InitiatorWaitForQuiescence : L) ≠ ResponderDeactivate by grind),
    if_neg (show (InitiatorWaitForQuiescence : L) ≠ ResponderCheck by grind),
    if_neg (show (InitiatorWaitForQuiescence : L) ≠ ResponderReactivate by grind),
    if_neg (show (InitiatorWaitForQuiescence : L) ≠ MainHandleInterrupt by grind),
    if_neg (show (InitiatorWaitForQuiescence : L) ≠ InitiatorLockPmap by grind),
    if_neg (show (InitiatorWaitForQuiescence : L) ≠ InitiatorForSend by grind),
    if_neg (show (InitiatorWaitForQuiescence : L) ≠ InitiatorCheckCpuPmap by grind),
    if_neg (show (InitiatorWaitForQuiescence : L) ≠ InitiatorLockAction by grind),
    if_neg (show (InitiatorWaitForQuiescence : L) ≠ InitiatorSetActionNeeded by grind),
    if_neg (show (InitiatorWaitForQuiescence : L) ≠ InitiatorUnlockAction by grind),
    if_neg (show (InitiatorWaitForQuiescence : L) ≠ InitiatorInterrupt by grind),
    if_pos rfl]

theorem tlbPot_v_InitiatorUpdateEntry : tlbPot (InitiatorUpdateEntry : L) = 4 := by
  unfold tlbPot
  rw [if_neg (show (InitiatorUpdateEntry : L) ≠ ResponderLockAction by grind),
    if_neg (show (InitiatorUpdateEntry : L) ≠ ResponderDeactivate by grind),
    if_neg (show (InitiatorUpdateEntry : L) ≠ ResponderCheck by grind),
    if_neg (show (InitiatorUpdateEntry : L) ≠ ResponderReactivate by grind),
    if_neg (show (InitiatorUpdateEntry : L) ≠ MainHandleInterrupt by grind),
    if_neg (show (InitiatorUpdateEntry : L) ≠ InitiatorLockPmap by grind),
    if_neg (show (InitiatorUpdateEntry : L) ≠ InitiatorForSend by grind),
    if_neg (show (InitiatorUpdateEntry : L) ≠ InitiatorCheckCpuPmap by grind),
    if_neg (show (InitiatorUpdateEntry : L) ≠ InitiatorLockAction by grind),
    if_neg (show (InitiatorUpdateEntry : L) ≠ InitiatorSetActionNeeded by grind),
    if_neg (show (InitiatorUpdateEntry : L) ≠ InitiatorUnlockAction by grind),
    if_neg (show (InitiatorUpdateEntry : L) ≠ InitiatorInterrupt by grind),
    if_neg (show (InitiatorUpdateEntry : L) ≠ InitiatorWaitForQuiescence by grind),
    if_pos rfl]

theorem tlbPot_v_InitiatorMaybeRefreshOwnTlb : tlbPot (InitiatorMaybeRefreshOwnTlb : L) = 4 := by
  unfold tlbPot
  rw [if_neg (show (InitiatorMaybeRefreshOwnTlb : L) ≠ ResponderLockAction by grind),
    if_neg (show (InitiatorMaybeRefreshOwnTlb : L) ≠ ResponderDeactivate by grind),
    if_neg (show (InitiatorMaybeRefreshOwnTlb : L) ≠ ResponderCheck by grind),
    if_neg (show (InitiatorMaybeRefreshOwnTlb : L) ≠ ResponderReactivate by grind),
    if_neg (show (InitiatorMaybeRefreshOwnTlb : L) ≠ MainHandleInterrupt by grind),
    if_neg (show (InitiatorMaybeRefreshOwnTlb : L) ≠ InitiatorLockPmap by grind),
    if_neg (show (InitiatorMaybeRefreshOwnTlb : L) ≠ InitiatorForSend by grind),
    if_neg (show (InitiatorMaybeRefreshOwnTlb : L) ≠ InitiatorCheckCpuPmap by grind),
    if_neg (show (InitiatorMaybeRefreshOwnTlb : L) ≠ InitiatorLockAction by grind),
    if_neg (show (InitiatorMaybeRefreshOwnTlb : L) ≠ InitiatorSetActionNeeded by grind),
    if_neg (show (InitiatorMaybeRefreshOwnTlb : L) ≠ InitiatorUnlockAction by grind),
    if_neg (show (InitiatorMaybeRefreshOwnTlb : L) ≠ InitiatorInterrupt by grind),
    if_neg (show (InitiatorMaybeRefreshOwnTlb : L) ≠ InitiatorWaitForQuiescence by grind),
    if_neg (show (InitiatorMaybeRefreshOwnTlb : L) ≠ InitiatorUpdateEntry by grind),
    if_pos rfl]

theorem tlbPot_v_InitiatorUnlockPmap : tlbPot (InitiatorUnlockPmap : L) = 4 := by
  unfold tlbPot
  rw [if_neg (show (InitiatorUnlockPmap : L) ≠ ResponderLockAction by grind),
    if_neg (show (InitiatorUnlockPmap : L) ≠ ResponderDeactivate by grind),
    if_neg (show (InitiatorUnlockPmap : L) ≠ ResponderCheck by grind),
    if_neg (show (InitiatorUnlockPmap : L) ≠ ResponderReactivate by grind),
    if_neg (show (InitiatorUnlockPmap : L) ≠ MainHandleInterrupt by grind),
    if_neg (show (InitiatorUnlockPmap : L) ≠ InitiatorLockPmap by grind),
    if_neg (show (InitiatorUnlockPmap : L) ≠ InitiatorForSend by grind),
    if_neg (show (InitiatorUnlockPmap : L) ≠ InitiatorCheckCpuPmap by grind),
    if_neg (show (InitiatorUnlockPmap : L) ≠ InitiatorLockAction by grind),
    if_neg (show (InitiatorUnlockPmap : L) ≠ InitiatorSetActionNeeded by grind),
    if_neg (show (InitiatorUnlockPmap : L) ≠ InitiatorUnlockAction by grind),
    if_neg (show (InitiatorUnlockPmap : L) ≠ InitiatorInterrupt by grind),
    if_neg (show (InitiatorUnlockPmap : L) ≠ InitiatorWaitForQuiescence by grind),
    if_neg (show (InitiatorUnlockPmap : L) ≠ InitiatorUpdateEntry by grind),
    if_neg (show (InitiatorUnlockPmap : L) ≠ InitiatorMaybeRefreshOwnTlb by grind),
    if_pos rfl]

theorem tlbPot_v_InitiatorReactivate : tlbPot (InitiatorReactivate : L) = 4 := by
  unfold tlbPot
  rw [if_neg (show (InitiatorReactivate : L) ≠ ResponderLockAction by grind),
    if_neg (show (InitiatorReactivate : L) ≠ ResponderDeactivate by grind),
    if_neg (show (InitiatorReactivate : L) ≠ ResponderCheck by grind),
    if_neg (show (InitiatorReactivate : L) ≠ ResponderReactivate by grind),
    if_neg (show (InitiatorReactivate : L) ≠ MainHandleInterrupt by grind),
    if_neg (show (InitiatorReactivate : L) ≠ InitiatorLockPmap by grind),
    if_neg (show (InitiatorReactivate : L) ≠ InitiatorForSend by grind),
    if_neg (show (InitiatorReactivate : L) ≠ InitiatorCheckCpuPmap by grind),
    if_neg (show (InitiatorReactivate : L) ≠ InitiatorLockAction by grind),
    if_neg (show (InitiatorReactivate : L) ≠ InitiatorSetActionNeeded by grind),
    if_neg (show (InitiatorReactivate : L) ≠ InitiatorUnlockAction by grind),
    if_neg (show (InitiatorReactivate : L) ≠ InitiatorInterrupt by grind),
    if_neg (show (InitiatorReactivate : L) ≠ InitiatorWaitForQuiescence by grind),
    if_neg (show (InitiatorReactivate : L) ≠ InitiatorUpdateEntry by grind),
    if_neg (show (InitiatorReactivate : L) ≠ InitiatorMaybeRefreshOwnTlb by grind),
    if_neg (show (InitiatorReactivate : L) ≠ InitiatorUnlockPmap by grind),
    if_pos rfl]

theorem tlbPot_v_ResponderCheck : tlbPot (ResponderCheck : L) = 2 := by
  unfold tlbPot
  rw [if_neg (show (ResponderCheck : L) ≠ ResponderLockAction by grind),
    if_neg (show (ResponderCheck : L) ≠ ResponderDeactivate by grind),
    if_pos rfl]

theorem tlbPot_v_ResponderDeactivate : tlbPot (ResponderDeactivate : L) = 1 := by
  unfold tlbPot
  rw [if_neg (show (ResponderDeactivate : L) ≠ ResponderLockAction by grind),
    if_pos rfl]

theorem tlbPot_v_ResponderLockAction : tlbPot (ResponderLockAction : L) = 0 := by
  unfold tlbPot
  rw [if_pos rfl]

theorem tlbPot_v_ResponderRefreshTlb : tlbPot (ResponderRefreshTlb : L) = 8 := by
  unfold tlbPot
  rw [if_neg (show (ResponderRefreshTlb : L) ≠ ResponderLockAction by grind),
    if_neg (show (ResponderRefreshTlb : L) ≠ ResponderDeactivate by grind),
    if_neg (show (ResponderRefreshTlb : L) ≠ ResponderCheck by grind),
    if_neg (show (ResponderRefreshTlb : L) ≠ ResponderReactivate by grind),
    if_neg (show (ResponderRefreshTlb : L) ≠ MainHandleInterrupt by grind),
    if_neg (show (ResponderRefreshTlb : L) ≠ InitiatorLockPmap by grind),
    if_neg (show (ResponderRefreshTlb : L) ≠ InitiatorForSend by grind),
    if_neg (show (ResponderRefreshTlb : L) ≠ InitiatorCheckCpuPmap by grind),
    if_neg (show (ResponderRefreshTlb : L) ≠ InitiatorLockAction by grind),
    if_neg (show (ResponderRefreshTlb : L) ≠ InitiatorSetActionNeeded by grind),
    if_neg (show (ResponderRefreshTlb : L) ≠ InitiatorUnlockAction by grind),
    if_neg (show (ResponderRefreshTlb : L) ≠ InitiatorInterrupt by grind),
    if_neg (show (ResponderRefreshTlb : L) ≠ InitiatorWaitForQuiescence by grind),
    if_neg (show (ResponderRefreshTlb : L) ≠ InitiatorUpdateEntry by grind),
    if_neg (show (ResponderRefreshTlb : L) ≠ InitiatorMaybeRefreshOwnTlb by grind),
    if_neg (show (ResponderRefreshTlb : L) ≠ InitiatorUnlockPmap by grind),
    if_neg (show (ResponderRefreshTlb : L) ≠ InitiatorReactivate by grind),
    if_neg (show (ResponderRefreshTlb : L) ≠ InitiatorDeactivate by grind),
    if_neg (show (ResponderRefreshTlb : L) ≠ MainChoose by grind),
    if_neg (show (ResponderRefreshTlb : L) ≠ MainCheck by grind)]

theorem tlbPot_v_ResponderClearActionNeeded : tlbPot (ResponderClearActionNeeded : L) = 8 := by
  unfold tlbPot
  rw [if_neg (show (ResponderClearActionNeeded : L) ≠ ResponderLockAction by grind),
    if_neg (show (ResponderClearActionNeeded : L) ≠ ResponderDeactivate by grind),
    if_neg (show (ResponderClearActionNeeded : L) ≠ ResponderCheck by grind),
    if_neg (show (ResponderClearActionNeeded : L) ≠ ResponderReactivate by grind),
    if_neg (show (ResponderClearActionNeeded : L) ≠ MainHandleInterrupt by grind),
    if_neg (show (ResponderClearActionNeeded : L) ≠ InitiatorLockPmap by grind),
    if_neg (show (ResponderClearActionNeeded : L) ≠ InitiatorForSend by grind),
    if_neg (show (ResponderClearActionNeeded : L) ≠ InitiatorCheckCpuPmap by grind),
    if_neg (show (ResponderClearActionNeeded : L) ≠ InitiatorLockAction by grind),
    if_neg (show (ResponderClearActionNeeded : L) ≠ InitiatorSetActionNeeded by grind),
    if_neg (show (ResponderClearActionNeeded : L) ≠ InitiatorUnlockAction by grind),
    if_neg (show (ResponderClearActionNeeded : L) ≠ InitiatorInterrupt by grind),
    if_neg (show (ResponderClearActionNeeded : L) ≠ InitiatorWaitForQuiescence by grind),
    if_neg (show (ResponderClearActionNeeded : L) ≠ InitiatorUpdateEntry by grind),
    if_neg (show (ResponderClearActionNeeded : L) ≠ InitiatorMaybeRefreshOwnTlb by grind),
    if_neg (show (ResponderClearActionNeeded : L) ≠ InitiatorUnlockPmap by grind),
    if_neg (show (ResponderClearActionNeeded : L) ≠ InitiatorReactivate by grind),
    if_neg (show (ResponderClearActionNeeded : L) ≠ InitiatorDeactivate by grind),
    if_neg (show (ResponderClearActionNeeded : L) ≠ MainChoose by grind),
    if_neg (show (ResponderClearActionNeeded : L) ≠ MainCheck by grind)]

theorem tlbPot_v_ResponderUnlockAction : tlbPot (ResponderUnlockAction : L) = 8 := by
  unfold tlbPot
  rw [if_neg (show (ResponderUnlockAction : L) ≠ ResponderLockAction by grind),
    if_neg (show (ResponderUnlockAction : L) ≠ ResponderDeactivate by grind),
    if_neg (show (ResponderUnlockAction : L) ≠ ResponderCheck by grind),
    if_neg (show (ResponderUnlockAction : L) ≠ ResponderReactivate by grind),
    if_neg (show (ResponderUnlockAction : L) ≠ MainHandleInterrupt by grind),
    if_neg (show (ResponderUnlockAction : L) ≠ InitiatorLockPmap by grind),
    if_neg (show (ResponderUnlockAction : L) ≠ InitiatorForSend by grind),
    if_neg (show (ResponderUnlockAction : L) ≠ InitiatorCheckCpuPmap by grind),
    if_neg (show (ResponderUnlockAction : L) ≠ InitiatorLockAction by grind),
    if_neg (show (ResponderUnlockAction : L) ≠ InitiatorSetActionNeeded by grind),
    if_neg (show (ResponderUnlockAction : L) ≠ InitiatorUnlockAction by grind),
    if_neg (show (ResponderUnlockAction : L) ≠ InitiatorInterrupt by grind),
    if_neg (show (ResponderUnlockAction : L) ≠ InitiatorWaitForQuiescence by grind),
    if_neg (show (ResponderUnlockAction : L) ≠ InitiatorUpdateEntry by grind),
    if_neg (show (ResponderUnlockAction : L) ≠ InitiatorMaybeRefreshOwnTlb by grind),
    if_neg (show (ResponderUnlockAction : L) ≠ InitiatorUnlockPmap by grind),
    if_neg (show (ResponderUnlockAction : L) ≠ InitiatorReactivate by grind),
    if_neg (show (ResponderUnlockAction : L) ≠ InitiatorDeactivate by grind),
    if_neg (show (ResponderUnlockAction : L) ≠ MainChoose by grind),
    if_neg (show (ResponderUnlockAction : L) ≠ MainCheck by grind)]

theorem tlbPot_v_ResponderReactivate : tlbPot (ResponderReactivate : L) = 3 := by
  unfold tlbPot
  rw [if_neg (show (ResponderReactivate : L) ≠ ResponderLockAction by grind),
    if_neg (show (ResponderReactivate : L) ≠ ResponderDeactivate by grind),
    if_neg (show (ResponderReactivate : L) ≠ ResponderCheck by grind),
    if_pos rfl]

theorem tlbPot_uncond (x : L) (h0 : tlbPot x ≠ 0) (h4 : tlbPot x ≠ 4)
    (hb : ¬ (x = Boot ∨ x = ResponderRefreshTlb ∨ x = ResponderClearActionNeeded ∨
      x = ResponderUnlockAction)) : tlbUncond x := by
  rcases pcLabel_EnumClass.complete x with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals (subst h; simp_all [tlbUncond, tlbPot_v_Boot, tlbPot_v_MainCheck, tlbPot_v_MainChoose, tlbPot_v_MainHandleInterrupt, tlbPot_v_InitiatorDeactivate, tlbPot_v_InitiatorLockPmap, tlbPot_v_InitiatorForSend, tlbPot_v_InitiatorCheckCpuPmap, tlbPot_v_InitiatorLockAction, tlbPot_v_InitiatorSetActionNeeded, tlbPot_v_InitiatorUnlockAction, tlbPot_v_InitiatorInterrupt, tlbPot_v_InitiatorWaitForQuiescence, tlbPot_v_InitiatorUpdateEntry, tlbPot_v_InitiatorMaybeRefreshOwnTlb, tlbPot_v_InitiatorUnlockPmap, tlbPot_v_InitiatorReactivate, tlbPot_v_ResponderCheck, tlbPot_v_ResponderDeactivate, tlbPot_v_ResponderLockAction, tlbPot_v_ResponderRefreshTlb, tlbPot_v_ResponderClearActionNeeded, tlbPot_v_ResponderUnlockAction, tlbPot_v_ResponderReactivate])

theorem tlbPot_inactive (x : L) (h : tlbPot x = 0 ∨ tlbPot x = 4) : tlbInactive x := by
  rcases pcLabel_EnumClass.complete x with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals (subst h; simp_all [tlbInactive, tlbPot_v_Boot, tlbPot_v_MainCheck, tlbPot_v_MainChoose, tlbPot_v_MainHandleInterrupt, tlbPot_v_InitiatorDeactivate, tlbPot_v_InitiatorLockPmap, tlbPot_v_InitiatorForSend, tlbPot_v_InitiatorCheckCpuPmap, tlbPot_v_InitiatorLockAction, tlbPot_v_InitiatorSetActionNeeded, tlbPot_v_InitiatorUnlockAction, tlbPot_v_InitiatorInterrupt, tlbPot_v_InitiatorWaitForQuiescence, tlbPot_v_InitiatorUpdateEntry, tlbPot_v_InitiatorMaybeRefreshOwnTlb, tlbPot_v_InitiatorUnlockPmap, tlbPot_v_InitiatorReactivate, tlbPot_v_ResponderCheck, tlbPot_v_ResponderDeactivate, tlbPot_v_ResponderLockAction, tlbPot_v_ResponderRefreshTlb, tlbPot_v_ResponderClearActionNeeded, tlbPot_v_ResponderUnlockAction, tlbPot_v_ResponderReactivate])

theorem tlb_pot_own {P M : Type} {pc : ℕ → P → L} {up wp : ℕ → P → M} {cur : ℕ → P → P}
    {todo : ℕ → P → P → Bool} {an intr al : ℕ → P → Bool} {pl : ℕ → M → Bool} {c : P} {m : ℕ}
    (h : tlbStep pc up wp cur todo an intr al pl c m)
    (han : an m c = true)
    (hnot : ¬ (pc m c = Boot ∨ pc m c = ResponderRefreshTlb ∨ pc m c = ResponderClearActionNeeded ∨
      pc m c = ResponderUnlockAction))
    (hint : intr m c = true ∨ (pc m c = ResponderCheck ∨ pc m c = ResponderDeactivate ∨
      pc m c = ResponderLockAction ∨ pc m c = ResponderReactivate))
    (hpl : pl m (up m c) = true) :
    tlbPot (pc (m+1) c) < tlbPot (pc m c) ∨ (tlbPot (pc (m+1) c) = 4 ∧ tlbPot (pc m c) = 4) := by
  simp only [tlbStep, tlbSimple] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals grind [tlbPot_v_Boot, tlbPot_v_MainCheck, tlbPot_v_MainChoose, tlbPot_v_MainHandleInterrupt, tlbPot_v_InitiatorDeactivate, tlbPot_v_InitiatorLockPmap, tlbPot_v_InitiatorForSend, tlbPot_v_InitiatorCheckCpuPmap, tlbPot_v_InitiatorLockAction, tlbPot_v_InitiatorSetActionNeeded, tlbPot_v_InitiatorUnlockAction, tlbPot_v_InitiatorInterrupt, tlbPot_v_InitiatorWaitForQuiescence, tlbPot_v_InitiatorUpdateEntry, tlbPot_v_InitiatorMaybeRefreshOwnTlb, tlbPot_v_InitiatorUnlockPmap, tlbPot_v_InitiatorReactivate, tlbPot_v_ResponderCheck, tlbPot_v_ResponderDeactivate, tlbPot_v_ResponderLockAction, tlbPot_v_ResponderRefreshTlb, tlbPot_v_ResponderClearActionNeeded, tlbPot_v_ResponderUnlockAction, tlbPot_v_ResponderReactivate]

end TlbPotLemmas
end

-- lemma module tlb_core3
section
section TlbCore3
variable {P M L : Type} [DecidableEq P] [DecidableEq L] [pcLabel_EnumClass L] {pc : ℕ → P → L}
  {up wp : ℕ → P → M} {cur : ℕ → P → P} {todo : ℕ → P → P → Bool} {an intr act al : ℕ → P → Bool}
  {pl : ℕ → M → Bool} {By En : P → ℕ → Prop}

theorem tlb_wfq_pot (H : TlbHyps pc up wp cur todo an intr act al pl By En) (q c : P)
    (T : P → Bool) (W : M) (k : ℕ)
    (hall : ∀ j, pc (k+j) q = InitiatorWaitForQuiescence ∧ (∀ y, todo (k+j) q y = T y) ∧ wp (k+j) q = W)
    (hcq : c ≠ q) (htodo : ∀ j, todo (k+j) q c = true) (hnb : ∀ j, pc (k+j) c ≠ Boot)
    (hup : ∀ j, up (k+j) c = up k c) (hd : up k c = W) :
    ∃ k', ∀ j, En q (k + k' + j) := by
  have hctx : ∀ j, up (k+j) c = wp (k+j) q := fun j => by rw [hup j, hd, (hall j).2.2]
  have han : ∀ j, an (k+j) c = true := fun j => H.invPh2n (k+j) q c (hall j).1 hcq (hnb j) (hctx j)
  have hnot : ∀ j, ¬ (pc (k+j) c = Boot ∨ pc (k+j) c = ResponderRefreshTlb ∨
      pc (k+j) c = ResponderClearActionNeeded ∨ pc (k+j) c = ResponderUnlockAction) :=
    fun j => H.invPh2pc (k+j) q c (hall j).1 hcq (hnb j) (hctx j)
  have hint : ∀ j, intr (k+j) c = true ∨ (pc (k+j) c = ResponderCheck ∨
      pc (k+j) c = ResponderDeactivate ∨ pc (k+j) c = ResponderLockAction ∨
      pc (k+j) c = ResponderReactivate) :=
    fun j => H.invPh2w (k+j) q c (hall j).1 hcq (hnb j) (hctx j)
  have hpl : ∀ j, pl (k+j) (up (k+j) c) = true := fun j => by
    rw [hctx j]; exact (H.invPL (k+j) _).2 ⟨q, by simp [tlbLR, (hall j).1], rfl⟩
  have hown : ∀ j, tlbStep pc up wp cur todo an intr al pl c (k+j) →
      tlbPot (pc (k+j+1) c) < tlbPot (pc (k+j) c) ∨
        (tlbPot (pc (k+j+1) c) = 4 ∧ tlbPot (pc (k+j) c) = 4) :=
    fun j hs => tlb_pot_own hs (han j) (hnot j) (hint j) (hpl j)
  have hle : ∀ j, tlbPot (pc (k+(j+1)) c) ≤ tlbPot (pc (k+j) c) := by
    intro j
    rw [← Nat.add_assoc]
    obtain ⟨a, ha⟩ := H.step (k+j)
    by_cases hca : c = a
    · rw [← hca] at ha
      rcases hown j ha with h | h <;> omega
    · simp [(tlb_frame ha c hca).1]
  obtain ⟨k1, hk1⟩ := tlb_eventually_const (fun j => tlbPot (pc (k+j) c)) hle
  have hk1' : ∀ j, tlbPot (pc (k+(k1+j)) c) = tlbPot (pc (k+k1) c) := hk1
  by_cases hv : tlbPot (pc (k+k1) c) = 0 ∨ tlbPot (pc (k+k1) c) = 4
  · refine ⟨k1, fun j => ?_⟩
    have hA := hall (k1 + j)
    rw [← Nat.add_assoc] at hA
    have hin : tlbInactive (pc (k + k1 + j) c) := by
      apply tlbPot_inactive
      rw [Nat.add_assoc, hk1' j]; exact hv
    apply H.enWait q (k + k1 + j) c hA.1 (by rw [Nat.add_assoc]; exact htodo (k1 + j))
    left
    cases hac : act (k + k1 + j) c with
    | false => rfl
    | true => exact absurd hin ((H.invAct _ c).1 hac)
  · exfalso
    push_neg at hv
    have hen : ∀ j, En c (k + k1 + j) := by
      intro j
      apply H.enUncond c
      apply tlbPot_uncond
      · rw [Nat.add_assoc, hk1' j]; exact hv.1
      · rw [Nat.add_assoc, hk1' j]; exact hv.2
      · rw [Nat.add_assoc]; exact hnot (k1 + j)
    obtain ⟨j, hj⟩ := H.wf c (k + k1) hen
    have hs := H.byStep c (k + k1 + j) hj
    rw [Nat.add_assoc] at hs
    have := hown (k1 + j) hs
    rw [show k + (k1 + j) + 1 = k + (k1 + (j + 1)) by omega, hk1' (j+1), hk1' j] at this
    rcases this with h | h
    · omega
    · exact hv.2 h.1

theorem tlb_wfq_en (H : TlbHyps pc up wp cur todo an intr act al pl By En) (q : P)
    (T : P → Bool) (W : M) (k : ℕ)
    (hall : ∀ j, pc (k+j) q = InitiatorWaitForQuiescence ∧ (∀ y, todo (k+j) q y = T y) ∧ wp (k+j) q = W) :
    ∃ k', ∀ j, En q (k + k' + j) := by
  by_cases hT : ∀ c, T c = false
  · refine ⟨0, fun j => ?_⟩
    rw [Nat.add_zero]
    exact H.enExit q (k + j) (hall j).1 (fun c => by rw [(hall j).2.1 c]; exact hT c)
  · push_neg at hT
    obtain ⟨c, hc⟩ := hT
    have hcT : T c = true := by simpa using hc
    have htodo : ∀ j, todo (k+j) q c = true := fun j => by rw [(hall j).2.1 c]; exact hcT
    have hnb : ∀ j, pc (k+j) c ≠ Boot := fun j => H.invTodo (k+j) q c (htodo j)
    by_cases hcq : c = q
    · refine ⟨0, fun j => ?_⟩
      rw [Nat.add_zero]
      apply H.enWait q (k+j) c (hall j).1 (htodo j)
      left
      cases ha : act (k+j) c with
      | false => rfl
      | true =>
        have h1 := (H.invAct (k+j) c).1 ha
        rw [hcq] at h1
        exact absurd (by simp [tlbInactive, (hall j).1]) h1
    · have hup : ∀ j, up (k+j) c = up k c := by
        intro j
        induction j with
        | zero => simp
        | succ n ih => rw [← Nat.add_assoc, tlb_up_stable H c (k+n) (hnb n)]; exact ih
      by_cases hd : up k c = W
      · exact tlb_wfq_pot H q c T W k hall hcq htodo hnb hup hd
      · refine ⟨0, fun j => ?_⟩
        rw [Nat.add_zero]
        apply H.enWait q (k+j) c (hall j).1 (htodo j)
        right
        rw [hup j, (hall j).2.2]; exact hd

theorem tlb_wfq_step (H : TlbHyps pc up wp cur todo an intr act al pl By En) (q : P)
    (T : P → Bool) (W : M) :
    ∀ k, pc k q = InitiatorWaitForQuiescence → (∀ y, todo k q y = T y) → wp k q = W →
      ∃ j, (pc (k+j) q = InitiatorUpdateEntry ∧ wp (k+j) q = W) ∨
        (pc (k+j) q = InitiatorWaitForQuiescence ∧ wp (k+j) q = W ∧
          (∀ y, todo (k+j) q y = true → T y = true) ∧ ∃ c0, T c0 = true ∧ todo (k+j) q c0 = false) := by
  intro k h1 h2 h3
  refine tlb_wf_ev H q
    (fun k => pc k q = InitiatorWaitForQuiescence ∧ (∀ y, todo k q y = T y) ∧ wp k q = W)
    (fun k => (pc k q = InitiatorUpdateEntry ∧ wp k q = W) ∨
        (pc k q = InitiatorWaitForQuiescence ∧ wp k q = W ∧
          (∀ y, todo k q y = true → T y = true) ∧ ∃ c0, T c0 = true ∧ todo k q c0 = false))
    ?_ ?_ ?_ k ⟨h1, h2, h3⟩
  · intro k a ⟨hA1, hA2, hA3⟩ haq ha
    obtain ⟨f1, -, f3, -, f5⟩ := tlb_frame ha q (Ne.symm haq)
    exact Or.inl ⟨by rw [f1]; exact hA1, fun y => by rw [f5]; exact hA2 y, by rw [f3]; exact hA3⟩
  · intro k ⟨hA1, hA2, hA3⟩ hs
    obtain ⟨-, e2, -, e4⟩ := tlb_eff_WFQ hs hA1
    rcases e4 with ⟨c, hc1, hc2, hc3, hc4⟩ | ⟨e4, -⟩
    · refine Or.inr ⟨hc2, by rw [e2]; exact hA3, fun y hy => ?_, c, by rw [← hA2 c]; exact hc1, hc3⟩
      by_cases hyc : y = c
      · rw [hyc, hc3] at hy; simp at hy
      · rw [hc4 y hyc, hA2 y] at hy; exact hy
    · exact Or.inl ⟨e4, by rw [e2]; exact hA3⟩
  · intro k hall
    exact tlb_wfq_en H q T W k hall

theorem tlb_wfq (H : TlbHyps pc up wp cur todo an intr act al pl By En) (q : P) (W : M) :
    ∀ n k, pc k q = InitiatorWaitForQuiescence → wp k q = W →
      (∃ Ls : List P, Ls.length ≤ n ∧ ∀ c, todo k q c = true → c ∈ Ls) →
      ∃ j, pc (k+j) q = InitiatorUpdateEntry ∧ wp (k+j) q = W := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk hw ⟨Ls, hlen, hcov⟩
    obtain ⟨j1, hres⟩ := tlb_wfq_step H q (todo k q) W k hk (fun y => rfl) hw
    rcases hres with ⟨hu, hw1⟩ | ⟨hq1, hw1, hsub, c0, hc0T, hc0⟩
    · exact ⟨j1, hu, hw1⟩
    · have hc0L : c0 ∈ Ls := hcov c0 hc0T
      have hlen' : (Ls.erase c0).length < n := by
        rw [List.length_erase_of_mem hc0L]
        have : 0 < Ls.length := List.length_pos_of_mem hc0L
        omega
      obtain ⟨j2, hj2a, hj2b⟩ := ih (Ls.erase c0).length hlen' (k + j1) hq1 hw1
        ⟨Ls.erase c0, le_refl _, fun c hc => by
          have hT := hsub c hc
          have hne : c ≠ c0 := by
            intro h; rw [h] at hc; rw [hc] at hc0; simp at hc0
          exact (List.mem_erase_of_ne hne).2 (hcov c hT)⟩
      exact ⟨j1 + j2, by rw [← Nat.add_assoc]; exact hj2a, by rw [← Nat.add_assoc]; exact hj2b⟩

theorem tlb_cover (H : TlbHyps pc up wp cur todo an intr act al pl By En) (q : P) (k : ℕ) :
    ∃ Ls : List P, Ls.length ≤ Ls.length ∧ ∀ c, todo k q c = true → c ∈ Ls := by
  obtain ⟨Ls, hLs⟩ := tlb_fin H k
  exact ⟨Ls, le_refl _, fun c hc => hLs c (H.invTodo k q c hc)⟩

end TlbCore3
end

-- lemma module tlb_core4
section
def tlbTgt {L : Type} [pcLabel_EnumClass L] (x : L) : Prop :=
  x = MainCheck ∨ x = ResponderClearActionNeeded

section TlbCore4
variable {P M L : Type} [DecidableEq P] [DecidableEq L] [pcLabel_EnumClass L] {pc : ℕ → P → L}
  {up wp : ℕ → P → M} {cur : ℕ → P → P} {todo : ℕ → P → P → Bool} {an intr act al : ℕ → P → Bool}
  {pl : ℕ → M → Bool} {By En : P → ℕ → Prop}

theorem tlb_release (H : TlbHyps pc up wp cur todo an intr act al pl By En) (q : P) (W : M) :
    ∀ k, tlbLR (pc k q) → wp k q = W → ∃ j, pc (k+j) q = InitiatorUnlockPmap ∧ wp (k+j) q = W := by
  have fromMR : ∀ k, pc k q = InitiatorMaybeRefreshOwnTlb → wp k q = W →
      ∃ j, pc (k+j) q = InitiatorUnlockPmap ∧ wp (k+j) q = W := by
    intro k h1 h2
    obtain ⟨j, b1, -, b3⟩ := tlb_move H q InitiatorMaybeRefreshOwnTlb
      (fun x => x = InitiatorUnlockPmap) (todo k q) W
      (fun k hx => H.enUncond q k (by rw [hx]; simp [tlbUncond]))
      (fun k hx hs => let e := tlb_eff_MaybeRefresh hs hx; ⟨e.1, e.2.2.2.2, e.2.2.1⟩)
      k h1 (fun y => rfl) h2
    exact ⟨j, b1, b3⟩
  have fromUE : ∀ k, pc k q = InitiatorUpdateEntry → wp k q = W →
      ∃ j, pc (k+j) q = InitiatorUnlockPmap ∧ wp (k+j) q = W := by
    intro k h1 h2
    obtain ⟨j1, b1, -, b3⟩ := tlb_move H q InitiatorUpdateEntry
      (fun x => x = InitiatorMaybeRefreshOwnTlb) (todo k q) W
      (fun k hx => H.enUncond q k (by rw [hx]; simp [tlbUncond]))
      (fun k hx hs => let e := tlb_eff_UpdateEntry hs hx; ⟨e.1, e.2.2.2.2, e.2.2.1⟩)
      k h1 (fun y => rfl) h2
    obtain ⟨j2, c1, c2⟩ := fromMR (k + j1) b1 b3
    exact ⟨j1 + j2, by rw [← Nat.add_assoc]; exact c1, by rw [← Nat.add_assoc]; exact c2⟩
  have fromWFQ : ∀ k, pc k q = InitiatorWaitForQuiescence → wp k q = W →
      ∃ j, pc (k+j) q = InitiatorUnlockPmap ∧ wp (k+j) q = W := by
    intro k h1 h2
    obtain ⟨Ls, hl, hc⟩ := tlb_cover H q k
    obtain ⟨j1, b1, b2⟩ := tlb_wfq H q W Ls.length k h1 h2 ⟨Ls, hl, hc⟩
    obtain ⟨j2, c1, c2⟩ := fromUE (k + j1) b1 b2
    exact ⟨j1 + j2, by rw [← Nat.add_assoc]; exact c1, by rw [← Nat.add_assoc]; exact c2⟩
  have fromLoop : ∀ k, (pc k q = InitiatorForSend ∨ pc k q = InitiatorCheckCpuPmap ∨
      pc k q = InitiatorLockAction ∨ pc k q = InitiatorSetActionNeeded ∨
      pc k q = InitiatorUnlockAction ∨ pc k q = InitiatorInterrupt) → wp k q = W →
      ∃ j, pc (k+j) q = InitiatorUnlockPmap ∧ wp (k+j) q = W := by
    intro k h1 h2
    obtain ⟨Ls, hl, hc⟩ := tlb_cover H q k
    obtain ⟨j1, b1, b2⟩ := tlb_loop H q W Ls.length k h1 h2 ⟨Ls, hl, hc⟩
    obtain ⟨j2, c1, c2⟩ := fromWFQ (k + j1) b1 b2
    exact ⟨j1 + j2, by rw [← Nat.add_assoc]; exact c1, by rw [← Nat.add_assoc]; exact c2⟩
  intro k hk hw
  unfold tlbLR at hk
  rcases hk with h | h | h | h | h | h | h | h | h | h
  · exact fromLoop k (Or.inl h) hw
  · exact fromLoop k (Or.inr (Or.inl h)) hw
  · exact fromLoop k (Or.inr (Or.inr (Or.inl h))) hw
  · exact fromLoop k (Or.inr (Or.inr (Or.inr (Or.inl h)))) hw
  · exact fromLoop k (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) hw
  · exact fromLoop k (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))) hw
  · exact fromWFQ k h hw
  · exact fromUE k h hw
  · exact fromMR k h hw
  · exact ⟨0, by simpa using h, by simpa using hw⟩

theorem tlb_plock (H : TlbHyps pc up wp cur todo an intr act al pl By En) (m : M) :
    ∀ k, pl k m = true → ∃ j, pl (k+j) m = false := by
  intro k hk
  obtain ⟨q, hq1, hq2⟩ := (H.invPL k m).1 hk
  obtain ⟨j1, hj1, hj2⟩ := tlb_release H q m k hq1 hq2
  have hother : ∀ t a, (pc t q = InitiatorUnlockPmap ∧ wp t q = m) → a ≠ q →
      tlbStep pc up wp cur todo an intr al pl a t →
      (pc (t+1) q = InitiatorUnlockPmap ∧ wp (t+1) q = m) ∨ pl (t+1) m = false := by
    intro t a ⟨hA1, hA2⟩ haq ha
    obtain ⟨f1, -, f3, -, -⟩ := tlb_frame ha q (Ne.symm haq)
    exact Or.inl ⟨by rw [f1]; exact hA1, by rw [f3]; exact hA2⟩
  have hown : ∀ t, (pc t q = InitiatorUnlockPmap ∧ wp t q = m) →
      tlbStep pc up wp cur todo an intr al pl q t → pl (t+1) m = false := by
    intro t ⟨hA1, hA2⟩ hs
    have e := tlb_eff_UnlockPmap hs hA1
    cases hpl : pl (t+1) m with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨q', hq'1, hq'2⟩ := (H.invPL (t+1) m).1 hpl
      by_cases hqq : q' = q
      · rw [hqq, e.1] at hq'1; unfold tlbLR at hq'1; grind
      · obtain ⟨f1, -, f3, -, -⟩ := tlb_frame hs q' hqq
        rw [f1] at hq'1; rw [f3] at hq'2
        exact hqq (H.invPLU t q' q hq'1 (by simp [tlbLR, hA1]) (by rw [hq'2, hA2]))
  have hen : ∀ t, (pc t q = InitiatorUnlockPmap ∧ wp t q = m) → En q t :=
    fun t ⟨hA1, _⟩ => H.enUncond q t (by rw [hA1]; simp [tlbUncond])
  obtain ⟨j2, hj3⟩ := tlb_wf H q (fun t => pc t q = InitiatorUnlockPmap ∧ wp t q = m)
    (fun t => pl t m = false) hother hown hen (k + j1) ⟨hj1, hj2⟩
  exact ⟨j1 + j2, by rw [← Nat.add_assoc]; exact hj3⟩

theorem tlb_boot (H : TlbHyps pc up wp cur todo an intr act al pl By En) (p : P) :
    ∀ k, pc k p = Boot → ∃ j, pc (k+j) p = MainCheck := by
  intro k hk
  by_contra hno
  push_neg at hno
  have hall : ∀ j, pc (k+j) p = Boot := by
    intro j
    induction j with
    | zero => simpa using hk
    | succ n ih =>
      obtain ⟨a, ha⟩ := H.step (k+n)
      by_cases hpa : p = a
      · rw [← hpa] at ha
        have h1 := (tlb_eff_Boot ha ih).1
        exact absurd (by rw [← Nat.add_assoc]; exact h1) (hno (n+1))
      · rw [← Nat.add_assoc, (tlb_frame ha p hpa).1]; exact ih
  obtain ⟨j, hj⟩ := H.sfBoot p k (fun j => by
    cases hpl : pl (k+j) (up (k+j) p) with
    | false => exact ⟨0, by simpa using hall j, up (k+j) p, by simpa using hpl⟩
    | true =>
      obtain ⟨j', hj'⟩ := tlb_plock H (up (k+j) p) (k+j) hpl
      exact ⟨j', by rw [Nat.add_assoc]; exact hall (j + j'), up (k+j) p, hj'⟩)
  exact hno (j+1) (by rw [← Nat.add_assoc]; exact hj)

theorem tlb_lockpmap (H : TlbHyps pc up wp cur todo an intr act al pl By En) (p : P) :
    ∀ k, pc k p = InitiatorLockPmap → ∃ j, pc (k+j) p = InitiatorForSend := by
  intro k hk
  by_contra hno
  push_neg at hno
  have hall : ∀ j, pc (k+j) p = InitiatorLockPmap ∧ wp (k+j) p = wp k p := by
    intro j
    induction j with
    | zero => exact ⟨by simpa using hk, by simp⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := H.step (k+n)
      by_cases hpa : p = a
      · rw [← hpa] at ha
        have h1 := (tlb_eff_LockPmap ha ih.1).1
        exact absurd (by rw [← Nat.add_assoc]; exact h1) (hno (n+1))
      · obtain ⟨f1, -, f3, -, -⟩ := tlb_frame ha p hpa
        rw [← Nat.add_assoc, f1, f3]; exact ih
  obtain ⟨j, hj⟩ := H.sfLockPmap p k (fun j => by
    cases hpl : pl (k+j) (wp k p) with
    | false => exact ⟨0, by simpa using (hall j).1, by simpa [(hall j).2] using hpl⟩
    | true =>
      obtain ⟨j', hj'⟩ := tlb_plock H (wp k p) (k+j) hpl
      refine ⟨j', ?_, ?_⟩
      · rw [Nat.add_assoc]; exact (hall (j + j')).1
      · rw [Nat.add_assoc, (hall (j + j')).2, ← Nat.add_assoc]; exact hj')
  exact hno (j+1) (by rw [← Nat.add_assoc]; exact hj)

theorem tlb_resplock (H : TlbHyps pc up wp cur todo an intr act al pl By En) (p : P) :
    ∀ k, pc k p = ResponderLockAction → ∃ j, pc (k+j) p = ResponderRefreshTlb := by
  intro k hk
  by_contra hno
  push_neg at hno
  have hall : ∀ j, pc (k+j) p = ResponderLockAction ∧ up (k+j) p = up k p := by
    intro j
    induction j with
    | zero => exact ⟨by simpa using hk, by simp⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := H.step (k+n)
      by_cases hpa : p = a
      · rw [← hpa] at ha
        have h1 := (tlb_eff_RespLock ha ih.1).1
        exact absurd (by rw [← Nat.add_assoc]; exact h1) (hno (n+1))
      · obtain ⟨f1, f2, -, -, -⟩ := tlb_frame ha p hpa
        rw [← Nat.add_assoc, f1, f2]; exact ih
  obtain ⟨j, hj⟩ := H.sfRespLock p k (fun j => by
    cases hpl : pl (k+j) (up k p) with
    | false => exact ⟨0, by simpa using (hall j).1, by simpa [(hall j).2] using hpl⟩
    | true =>
      obtain ⟨j', hj'⟩ := tlb_plock H (up k p) (k+j) hpl
      refine ⟨j', ?_, ?_⟩
      · rw [Nat.add_assoc]; exact (hall (j + j')).1
      · rw [Nat.add_assoc, (hall (j + j')).2, ← Nat.add_assoc]; exact hj')
  exact hno (j+1) (by rw [← Nat.add_assoc]; exact hj)

theorem tlb_chain {p : P} {X : L} (S : L → Prop)
    (h1 : ∀ k, pc k p = X → ∃ j, S (pc (k+j) p))
    (h2 : ∀ k, S (pc k p) → ∃ j, tlbTgt (pc (k+j) p)) :
    ∀ k, pc k p = X → ∃ j, tlbTgt (pc (k+j) p) := by
  intro k hk
  obtain ⟨j1, hj1⟩ := h1 k hk
  obtain ⟨j2, hj2⟩ := h2 (k + j1) hj1
  exact ⟨j1 + j2, by rw [← Nat.add_assoc]; exact hj2⟩

theorem tlb_progress (H : TlbHyps pc up wp cur todo an intr act al pl By En) (p : P) :
    ∀ k, ∃ j, tlbTgt (pc (k+j) p) := by
  have en : ∀ X : L, tlbUncond X → ∀ k, pc k p = X → En p k :=
    fun X hX k hk => H.enUncond p k (by rw [hk]; exact hX)
  have tgt0 : ∀ k, tlbTgt (pc k p) → ∃ j, tlbTgt (pc (k+j) p) := fun k h => ⟨0, by simpa using h⟩
  have fRefresh : ∀ k, pc k p = ResponderRefreshTlb → ∃ j, tlbTgt (pc (k+j) p) :=
    tlb_chain (fun x => x = ResponderClearActionNeeded)
      (tlb_move0 H p ResponderRefreshTlb (fun x => x = ResponderClearActionNeeded)
        (en _ (by simp [tlbUncond])) (fun k hx hs => (tlb_eff_RespRefresh hs hx).1))
      (fun k hk => tgt0 k (Or.inr hk))
  have fRespLock : ∀ k, pc k p = ResponderLockAction → ∃ j, tlbTgt (pc (k+j) p) :=
    tlb_chain (fun x => x = ResponderRefreshTlb) (tlb_resplock H p) fRefresh
  have fDeact : ∀ k, pc k p = ResponderDeactivate → ∃ j, tlbTgt (pc (k+j) p) :=
    tlb_chain (fun x => x = ResponderLockAction)
      (tlb_move0 H p ResponderDeactivate (fun x => x = ResponderLockAction)
        (en _ (by simp [tlbUncond])) (fun k hx hs => (tlb_eff_RespDeact hs hx).1)) fRespLock
  have fRespCheck : ∀ k, pc k p = ResponderCheck → ∃ j, tlbTgt (pc (k+j) p) :=
    tlb_chain (fun x => x = ResponderDeactivate ∨ x = MainCheck)
      (tlb_move0 H p ResponderCheck (fun x => x = ResponderDeactivate ∨ x = MainCheck)
        (en _ (by simp [tlbUncond])) (fun k hx hs => by
          have e := tlb_eff_RespCheck hs hx
          cases ha : an k p
          · exact Or.inr (e.2.1 ha)
          · exact Or.inl (e.1 ha)))
      (fun k hk => by
        rcases hk with h | h
        · exact fDeact k h
        · exact tgt0 k (Or.inl h))
  have fRespReact : ∀ k, pc k p = ResponderReactivate → ∃ j, tlbTgt (pc (k+j) p) :=
    tlb_chain (fun x => x = ResponderCheck)
      (tlb_move0 H p ResponderReactivate (fun x => x = ResponderCheck)
        (en _ (by simp [tlbUncond])) (fun k hx hs => (tlb_eff_RespReact hs hx).1)) fRespCheck
  have fRespUnlock : ∀ k, pc k p = ResponderUnlockAction → ∃ j, tlbTgt (pc (k+j) p) :=
    tlb_chain (fun x => x = ResponderReactivate)
      (tlb_move0 H p ResponderUnlockAction (fun x => x = ResponderReactivate)
        (en _ (by simp [tlbUncond])) (fun k hx hs => (tlb_eff_RespUnlock hs hx).1)) fRespReact
  have fMHI : ∀ k, pc k p = MainHandleInterrupt → ∃ j, tlbTgt (pc (k+j) p) :=
    tlb_chain (fun x => x = ResponderCheck ∨ x = MainCheck)
      (tlb_move0 H p MainHandleInterrupt (fun x => x = ResponderCheck ∨ x = MainCheck)
        (en _ (by simp [tlbUncond])) (fun k hx hs => by
          have e := tlb_eff_MHI hs hx
          cases ha : intr k p
          · exact Or.inr (e.2.1 ha)
          · exact Or.inl (e.1 ha)))
      (fun k hk => by
        rcases hk with h | h
        · exact fRespCheck k h
        · exact tgt0 k (Or.inl h))
  have fReact : ∀ k, pc k p = InitiatorReactivate → ∃ j, tlbTgt (pc (k+j) p) :=
    tlb_chain (fun x => x = MainHandleInterrupt)
      (tlb_move0 H p InitiatorReactivate (fun x => x = MainHandleInterrupt)
        (en _ (by simp [tlbUncond])) (fun k hx hs => (tlb_eff_Reactivate hs hx).1)) fMHI
  have fUnlockPmap : ∀ k, pc k p = InitiatorUnlockPmap → ∃ j, tlbTgt (pc (k+j) p) :=
    tlb_chain (fun x => x = InitiatorReactivate)
      (tlb_move0 H p InitiatorUnlockPmap (fun x => x = InitiatorReactivate)
        (en _ (by simp [tlbUncond])) (fun k hx hs => (tlb_eff_UnlockPmap hs hx).1)) fReact
  have fLR : ∀ k, tlbLR (pc k p) → ∃ j, tlbTgt (pc (k+j) p) := by
    intro k hk
    obtain ⟨j1, h1, -⟩ := tlb_release H p (wp k p) k hk rfl
    obtain ⟨j2, h2⟩ := fUnlockPmap (k + j1) h1
    exact ⟨j1 + j2, by rw [← Nat.add_assoc]; exact h2⟩
  have fLockPmap : ∀ k, pc k p = InitiatorLockPmap → ∃ j, tlbTgt (pc (k+j) p) :=
    tlb_chain (fun x => x = InitiatorForSend) (tlb_lockpmap H p)
      (fun k hk => fLR k (by rw [hk]; simp [tlbLR]))
  have fInitDeact : ∀ k, pc k p = InitiatorDeactivate → ∃ j, tlbTgt (pc (k+j) p) :=
    tlb_chain (fun x => x = InitiatorLockPmap)
      (tlb_move0 H p InitiatorDeactivate (fun x => x = InitiatorLockPmap)
        (en _ (by simp [tlbUncond])) (fun k hx hs => (tlb_eff_InitDeact hs hx).1)) fLockPmap
  have fMainChoose : ∀ k, pc k p = MainChoose → ∃ j, tlbTgt (pc (k+j) p) :=
    tlb_chain (fun x => x = InitiatorDeactivate ∨ x = MainHandleInterrupt)
      (tlb_move0 H p MainChoose (fun x => x = InitiatorDeactivate ∨ x = MainHandleInterrupt)
        (en _ (by simp [tlbUncond])) (fun k hx hs => (tlb_eff_MainChoose hs hx).1))
      (fun k hk => by
        rcases hk with h | h
        · exact fInitDeact k h
        · exact fMHI k h)
  have fBoot : ∀ k, pc k p = Boot → ∃ j, tlbTgt (pc (k+j) p) :=
    tlb_chain (fun x => x = MainCheck) (tlb_boot H p) (fun k hk => tgt0 k (Or.inl hk))
  intro k
  rcases pcLabel_EnumClass.complete (pc k p) with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact fBoot k h
  · exact tgt0 k (Or.inl h)
  · exact fMainChoose k h
  · exact fMHI k h
  · exact fInitDeact k h
  · exact fLockPmap k h
  · exact fLR k (by rw [h]; simp [tlbLR])
  · exact fLR k (by rw [h]; simp [tlbLR])
  · exact fLR k (by rw [h]; simp [tlbLR])
  · exact fLR k (by rw [h]; simp [tlbLR])
  · exact fLR k (by rw [h]; simp [tlbLR])
  · exact fLR k (by rw [h]; simp [tlbLR])
  · exact fLR k (by rw [h]; simp [tlbLR])
  · exact fLR k (by rw [h]; simp [tlbLR])
  · exact fLR k (by rw [h]; simp [tlbLR])
  · exact fLR k (by rw [h]; simp [tlbLR])
  · exact fReact k h
  · exact fRespCheck k h
  · exact fDeact k h
  · exact fRespLock k h
  · exact fRefresh k h
  · exact tgt0 k (Or.inr h)
  · exact fRespUnlock k h
  · exact fRespReact k h

theorem tlb_main (H : TlbHyps pc up wp cur todo an intr act al pl By En) :
    ∀ p k, ∃ j, pc (k + j) p = MainCheck ∨ pc (k + j) p = ResponderClearActionNeeded :=
  fun p k => tlb_progress H p k

end TlbCore4
end

-- lemma module tlb_bridge
section
theorem tlb_fupd {α β : Type} {p : α} {v : β} {f g : α → β} {inst : ∀ x, Decidable (p = x)}
    (h : (fun x => @ite β (p = x) (inst x) v (f x)) = g) : g p = v ∧ ∀ x, x ≠ p → g x = f x := by
  subst h
  exact ⟨if_pos rfl, fun x hx => if_neg (Ne.symm hx)⟩

theorem tlb_fupd2p {α β : Type} {p c : α} {v : β} {f g : α → α → β}
    {inst : ∀ x y, Decidable (p = x ∧ c = y)}
    (h : (fun x y => @ite β (p = x ∧ c = y) (inst x y) v (f x y)) = g) :
    g p c = v ∧ ∀ x y, (x ≠ p ∨ y ≠ c) → g x y = f x y := by
  subst h
  refine ⟨if_pos ⟨rfl, rfl⟩, fun x y hxy => if_neg ?_⟩
  rintro ⟨h1, h2⟩
  rcases hxy with h | h
  · exact h h1.symm
  · exact h h2.symm

theorem tlb_fupd2r {α β : Type} {p : α} {r : α → β} {f g : α → α → β} {inst : ∀ x, Decidable (p = x)}
    (h : (fun x y => @ite β (p = x) (inst x) (r y) (f x y)) = g) :
    ∀ x, x ≠ p → ∀ y, g x y = f x y := by
  subst h
  intro x hx y
  exact if_neg (Ne.symm hx)

theorem tlb_ex_ite {α : Type} {c : Prop} {inst : Decidable c} {g : Prop} {X Y : α} (hg : g) :
    ∃ s', g ∧ (@ite Prop c inst (X = s') (Y = s')) := by
  by_cases hc : c
  · exact ⟨X, hg, by rw [if_pos hc]⟩
  · exact ⟨Y, hg, by rw [if_neg hc]⟩

theorem tlb_mk_simple {P M L : Type} [pcLabel_EnumClass L] {pc : ℕ → P → L} {up wp : ℕ → P → M}
    {cur : ℕ → P → P} {todo : ℕ → P → P → Bool} {q : P} {k : ℕ} {A B : L}
    (h0 : pc k q = A) (h1 : pc (k+1) q = B) (h2 : ∀ x, x ≠ q → pc (k+1) x = pc k x)
    (h3 : up (k+1) = up k) (h4 : wp (k+1) = wp k) (h5 : cur (k+1) = cur k)
    (h6 : todo (k+1) = todo k) :
    tlbSimple pc up wp cur todo q k A B := ⟨h0, h1, h2, h3, h4, h5, h6⟩
end

set_option maxHeartbeats 400000000 in
set_option veil.smt.trust false in
prove_temporal_by [NonStarvation]
  set_option maxHeartbeats 400000000 in
  set_option veil.temporal.moduleAtoms true in
    intro hFair
    have hI1 := initializer.ext.tr_abstract _ _ _ _ _ _ _ th _ _ hInit
    simp only [nextSimp, substateSimp] at hI1
    dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at hI1
    simp only [State.mk.injEq] at hI1
    let Grp : processor → Lentil.action σ := fun q => Lentil.action_of_pred
        [tlfml| ⟨ BootProcessor q · ⟩ ∨ ⟨ MainCheckTlb q ⟩ ∨ ⟨ ChooseInitiator q ⟩ ∨ ⟨ SkipInitiator q ⟩ ∨
        ⟨ HandleInterrupt q ⟩ ∨ ⟨ BeginShootdown q · ⟩ ∨ ⟨ AcquirePmapLock q ⟩ ∨
        ⟨ SelectShootdownCpu q · ⟩ ∨ ⟨ ExitShootdownCpuLoop q ⟩ ∨ ⟨ CheckCpuPmap q ⟩ ∨
        ⟨ AcquireActionLockForCpu q ⟩ ∨ ⟨ SetActionNeeded q ⟩ ∨ ⟨ UnlockActionForCpu q ⟩ ∨
        ⟨ InterruptCpu q ⟩ ∨ ⟨ WaitForCpuQuiescence q · ⟩ ∨ ⟨ ExitQuiescenceLoop q ⟩ ∨
        ⟨ UpdatePageEntry q · ⟩ ∨ ⟨ MaybeRefreshOwnTlb q ⟩ ∨ ⟨ UnlockPmap q ⟩ ∨ ⟨ ReactivateInitiator q ⟩ ∨
        ⟨ CheckActionNeeded q ⟩ ∨ ⟨ DeactivateResponder q ⟩ ∨ ⟨ AcquireResponderActionLock q ⟩ ∨
        ⟨ RefreshTlbFromPmap q ⟩ ∨ ⟨ ClearActionNeeded q ⟩ ∨ ⟨ UnlockResponderAction q ⟩ ∨
        ⟨ ReactivateResponder q ⟩]
    let PC : ℕ → processor → pcLabel := fun n => (χ_rep State.Label.pc).get (getFrom (e (i + n)) : State χ).pc
    let UP : ℕ → processor → pmap := fun n => (χ_rep State.Label.userpmap).get (getFrom (e (i + n)) : State χ).userpmap
    let WP : ℕ → processor → pmap := fun n => (χ_rep State.Label.writepmap).get (getFrom (e (i + n)) : State χ).writepmap
    let CUR : ℕ → processor → processor := fun n => (χ_rep State.Label.currentcpu).get (getFrom (e (i + n)) : State χ).currentcpu
    let TODO : ℕ → processor → processor → Bool := fun n => (χ_rep State.Label.todo).get (getFrom (e (i + n)) : State χ).todo
    let AN : ℕ → processor → Bool := fun n => (χ_rep State.Label.actionneeded).get (getFrom (e (i + n)) : State χ).actionneeded
    let INTR : ℕ → processor → Bool := fun n => (χ_rep State.Label.interrupt).get (getFrom (e (i + n)) : State χ).interrupt
    let ACT : ℕ → processor → Bool := fun n => (χ_rep State.Label.active).get (getFrom (e (i + n)) : State χ).active
    let AL : ℕ → processor → Bool := fun n => (χ_rep State.Label.actionlock).get (getFrom (e (i + n)) : State χ).actionlock
    let PL : ℕ → pmap → Bool := fun n => (χ_rep State.Label.plock).get (getFrom (e (i + n)) : State χ).plock
    let By : processor → ℕ → Prop := fun q n => Grp q (e (i + n)) (e (i + n + 1))
    let En : processor → ℕ → Prop := fun q n => Lentil.enabled (Grp q) (e (i + n))
    have conv : ∀ q n, By q n → tlbStep PC UP WP CUR TODO AN INTR AL PL q n := by
      intro q n h
      simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred] at h
      rcases h with ⟨m, h⟩ | h | h | h | h | ⟨m, h⟩ | h | ⟨cpu, h⟩ | h | h | h | h | h | h | ⟨cpu, h⟩ | h | ⟨pe, h⟩ | h | h | h | h | h | h | h | h | h | h
      · -- BootProcessor
        have h1 := BootProcessor.ext.tr_abstract _ _ _ _ _ _ _ q m th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, g2, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inl (⟨g1, (tlb_fupd fpc).1, (tlb_fupd fpc).2, (tlb_fupd fup).2, fwp.symm, fcur.symm, ftodo.symm⟩)
      · -- MainCheckTlb
        have h1 := MainCheckTlb.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inr (Or.inl (tlb_mk_simple (pc := PC) (up := UP) (wp := WP) (cur := CUR) (todo := TODO) (k := n) g1 (tlb_fupd fpc).1 (tlb_fupd fpc).2 fup.symm fwp.symm fcur.symm ftodo.symm))
      · -- ChooseInitiator
        have h1 := ChooseInitiator.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inr (Or.inr (Or.inl (tlb_mk_simple (pc := PC) (up := UP) (wp := WP) (cur := CUR) (todo := TODO) (k := n) g1 (tlb_fupd fpc).1 (tlb_fupd fpc).2 fup.symm fwp.symm fcur.symm ftodo.symm)))
      · -- SkipInitiator
        have h1 := SkipInitiator.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inl (tlb_mk_simple (pc := PC) (up := UP) (wp := WP) (cur := CUR) (todo := TODO) (k := n) g1 (tlb_fupd fpc).1 (tlb_fupd fpc).2 fup.symm fwp.symm fcur.symm ftodo.symm))))
      · -- HandleInterrupt
        have h1 := HandleInterrupt.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, hif⟩ := h1
        split at hif
        next hc =>
          obtain ⟨fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := hif
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨g1, Or.inl ⟨hc, (tlb_fupd fpc).1⟩, (tlb_fupd fpc).2, fup.symm, fwp.symm, fcur.symm, ftodo.symm⟩)))))
        next hc =>
          obtain ⟨fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := hif
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨g1, Or.inr ⟨Bool.eq_false_iff.mpr hc, (tlb_fupd fpc).1⟩, (tlb_fupd fpc).2, fup.symm, fwp.symm, fcur.symm, ftodo.symm⟩)))))
      · -- BeginShootdown
        have h1 := BeginShootdown.ext.tr_abstract _ _ _ _ _ _ _ q m th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨g1, (tlb_fupd fpc).1, (tlb_fupd fpc).2, fup.symm, (tlb_fupd fwp).2, fcur.symm, ftodo.symm⟩))))))
      · -- AcquirePmapLock
        have h1 := AcquirePmapLock.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, g2, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨g1, (tlb_fupd fpc).1, (tlb_fupd fpc).2, fup.symm, fwp.symm, fcur.symm, tlb_fupd2r ftodo⟩)))))))
      · -- SelectShootdownCpu
        have h1 := SelectShootdownCpu.ext.tr_abstract _ _ _ _ _ _ _ q cpu th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, g2, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨cpu, g1, g2, (tlb_fupd fpc).1, (tlb_fupd fpc).2, fup.symm, fwp.symm, (tlb_fupd fcur).2, (tlb_fupd2p ftodo).1, (tlb_fupd2p ftodo).2⟩))))))))
      · -- ExitShootdownCpuLoop
        have h1 := ExitShootdownCpuLoop.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, g2, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨g1, (tlb_fupd fpc).1, (tlb_fupd fpc).2, fup.symm, fwp.symm, fcur.symm, tlb_fupd2r ftodo⟩)))))))))
      · -- CheckCpuPmap
        have h1 := CheckCpuPmap.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, hif⟩ := h1
        split at hif
        next hc =>
          obtain ⟨fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := hif
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨g1, Or.inl (tlb_fupd fpc).1, (tlb_fupd fpc).2, fup.symm, fwp.symm, fcur.symm, ftodo.symm⟩))))))))))
        next hc =>
          obtain ⟨fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := hif
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨g1, Or.inr (tlb_fupd fpc).1, (tlb_fupd fpc).2, fup.symm, fwp.symm, fcur.symm, ftodo.symm⟩))))))))))
      · -- AcquireActionLockForCpu
        have h1 := AcquireActionLockForCpu.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, g2, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨Bool.eq_false_iff.mpr g2, tlb_mk_simple (pc := PC) (up := UP) (wp := WP) (cur := CUR) (todo := TODO) (k := n) g1 (tlb_fupd fpc).1 (tlb_fupd fpc).2 fup.symm fwp.symm fcur.symm ftodo.symm⟩)))))))))))
      · -- SetActionNeeded
        have h1 := SetActionNeeded.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tlb_mk_simple (pc := PC) (up := UP) (wp := WP) (cur := CUR) (todo := TODO) (k := n) g1 (tlb_fupd fpc).1 (tlb_fupd fpc).2 fup.symm fwp.symm fcur.symm ftodo.symm))))))))))))
      · -- UnlockActionForCpu
        have h1 := UnlockActionForCpu.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tlb_mk_simple (pc := PC) (up := UP) (wp := WP) (cur := CUR) (todo := TODO) (k := n) g1 (tlb_fupd fpc).1 (tlb_fupd fpc).2 fup.symm fwp.symm fcur.symm ftodo.symm)))))))))))))
      · -- InterruptCpu
        have h1 := InterruptCpu.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tlb_mk_simple (pc := PC) (up := UP) (wp := WP) (cur := CUR) (todo := TODO) (k := n) g1 (tlb_fupd fpc).1 (tlb_fupd fpc).2 fup.symm fwp.symm fcur.symm ftodo.symm))))))))))))))
      · -- WaitForCpuQuiescence
        have h1 := WaitForCpuQuiescence.ext.tr_abstract _ _ _ _ _ _ _ q cpu th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, g2, g3, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨cpu, g1, g2, fpc.symm, fup.symm, fwp.symm, fcur.symm, (tlb_fupd2p ftodo).1, (tlb_fupd2p ftodo).2⟩)))))))))))))))
      · -- ExitQuiescenceLoop
        have h1 := ExitQuiescenceLoop.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, g2, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tlb_mk_simple (pc := PC) (up := UP) (wp := WP) (cur := CUR) (todo := TODO) (k := n) g1 (tlb_fupd fpc).1 (tlb_fupd fpc).2 fup.symm fwp.symm fcur.symm ftodo.symm))))))))))))))))
      · -- UpdatePageEntry
        have h1 := UpdatePageEntry.ext.tr_abstract _ _ _ _ _ _ _ q pe th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tlb_mk_simple (pc := PC) (up := UP) (wp := WP) (cur := CUR) (todo := TODO) (k := n) g1 (tlb_fupd fpc).1 (tlb_fupd fpc).2 fup.symm fwp.symm fcur.symm ftodo.symm)))))))))))))))))
      · -- MaybeRefreshOwnTlb
        have h1 := MaybeRefreshOwnTlb.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, hif⟩ := h1
        split at hif
        next hc =>
          obtain ⟨fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := hif
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tlb_mk_simple (pc := PC) (up := UP) (wp := WP) (cur := CUR) (todo := TODO) (k := n) g1 (tlb_fupd fpc).1 (tlb_fupd fpc).2 fup.symm fwp.symm fcur.symm ftodo.symm))))))))))))))))))
        next hc =>
          obtain ⟨fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := hif
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tlb_mk_simple (pc := PC) (up := UP) (wp := WP) (cur := CUR) (todo := TODO) (k := n) g1 (tlb_fupd fpc).1 (tlb_fupd fpc).2 fup.symm fwp.symm fcur.symm ftodo.symm))))))))))))))))))
      · -- UnlockPmap
        have h1 := UnlockPmap.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tlb_mk_simple (pc := PC) (up := UP) (wp := WP) (cur := CUR) (todo := TODO) (k := n) g1 (tlb_fupd fpc).1 (tlb_fupd fpc).2 fup.symm fwp.symm fcur.symm ftodo.symm)))))))))))))))))))
      · -- ReactivateInitiator
        have h1 := ReactivateInitiator.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tlb_mk_simple (pc := PC) (up := UP) (wp := WP) (cur := CUR) (todo := TODO) (k := n) g1 (tlb_fupd fpc).1 (tlb_fupd fpc).2 fup.symm fwp.symm fcur.symm ftodo.symm))))))))))))))))))))
      · -- CheckActionNeeded
        have h1 := CheckActionNeeded.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, hif⟩ := h1
        split at hif
        next hc =>
          obtain ⟨fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := hif
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨g1, Or.inl ⟨hc, (tlb_fupd fpc).1⟩, (tlb_fupd fpc).2, fup.symm, fwp.symm, fcur.symm, ftodo.symm⟩)))))))))))))))))))))
        next hc =>
          obtain ⟨fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := hif
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨g1, Or.inr ⟨Bool.eq_false_iff.mpr hc, (tlb_fupd fpc).1⟩, (tlb_fupd fpc).2, fup.symm, fwp.symm, fcur.symm, ftodo.symm⟩)))))))))))))))))))))
      · -- DeactivateResponder
        have h1 := DeactivateResponder.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tlb_mk_simple (pc := PC) (up := UP) (wp := WP) (cur := CUR) (todo := TODO) (k := n) g1 (tlb_fupd fpc).1 (tlb_fupd fpc).2 fup.symm fwp.symm fcur.symm ftodo.symm))))))))))))))))))))))
      · -- AcquireResponderActionLock
        have h1 := AcquireResponderActionLock.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, g2, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨Bool.eq_false_iff.mpr g2, tlb_mk_simple (pc := PC) (up := UP) (wp := WP) (cur := CUR) (todo := TODO) (k := n) g1 (tlb_fupd fpc).1 (tlb_fupd fpc).2 fup.symm fwp.symm fcur.symm ftodo.symm⟩)))))))))))))))))))))))
      · -- RefreshTlbFromPmap
        have h1 := RefreshTlbFromPmap.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tlb_mk_simple (pc := PC) (up := UP) (wp := WP) (cur := CUR) (todo := TODO) (k := n) g1 (tlb_fupd fpc).1 (tlb_fupd fpc).2 fup.symm fwp.symm fcur.symm ftodo.symm))))))))))))))))))))))))
      · -- ClearActionNeeded
        have h1 := ClearActionNeeded.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tlb_mk_simple (pc := PC) (up := UP) (wp := WP) (cur := CUR) (todo := TODO) (k := n) g1 (tlb_fupd fpc).1 (tlb_fupd fpc).2 fup.symm fwp.symm fcur.symm ftodo.symm)))))))))))))))))))))))))
      · -- UnlockResponderAction
        have h1 := UnlockResponderAction.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (tlb_mk_simple (pc := PC) (up := UP) (wp := WP) (cur := CUR) (todo := TODO) (k := n) g1 (tlb_fupd fpc).1 (tlb_fupd fpc).2 fup.symm fwp.symm fcur.symm ftodo.symm))))))))))))))))))))))))))
      · -- ReactivateResponder
        have h1 := ReactivateResponder.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ h
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        unfold tlbStep
        obtain ⟨g1, fpc, fup, fwp, fal, fan, fact, fint, fcur, fpl, ftlb, fpe, ftodo, ferr⟩ := h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((tlb_mk_simple (pc := PC) (up := UP) (wp := WP) (cur := CUR) (todo := TODO) (k := n) g1 (tlb_fupd fpc).1 (tlb_fupd fpc).2 fup.symm fwp.symm fcur.symm ftodo.symm)))))))))))))))))))))))))))
    have enBoot : ∀ n (q : processor) (m : pmap), PC n q = Boot → PL n m = false → Lentil.enabled (BootProcessor.ext.tr _ _ _ _ _ _ _ q m th) (e (i + n)) := by
      intro n q m hg1 hg2
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, hg1, Bool.eq_false_iff.mp hg2, rfl⟩
    have enMainCheckTlb : ∀ n (q : processor) , PC n q = MainCheck → Lentil.enabled (MainCheckTlb.ext.tr _ _ _ _ _ _ _ q th) (e (i + n)) := by
      intro n q hg1
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, hg1, rfl⟩
    have enChoose : ∀ n (q : processor) , PC n q = MainChoose → Lentil.enabled (ChooseInitiator.ext.tr _ _ _ _ _ _ _ q th) (e (i + n)) := by
      intro n q hg1
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, hg1, rfl⟩
    have enHandle : ∀ n (q : processor) , PC n q = MainHandleInterrupt → Lentil.enabled (HandleInterrupt.ext.tr _ _ _ _ _ _ _ q th) (e (i + n)) := by
      intro n q hg1
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact tlb_ex_ite hg1
    have enBegin : ∀ n (q : processor) (m : pmap), PC n q = InitiatorDeactivate → Lentil.enabled (BeginShootdown.ext.tr _ _ _ _ _ _ _ q m th) (e (i + n)) := by
      intro n q m hg1
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, hg1, rfl⟩
    have enAcqPmap : ∀ n (q : processor) , PC n q = InitiatorLockPmap → PL n (WP n q) = false → Lentil.enabled (AcquirePmapLock.ext.tr _ _ _ _ _ _ _ q th) (e (i + n)) := by
      intro n q hg1 hg2
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, hg1, Bool.eq_false_iff.mp hg2, rfl⟩
    have enSelect : ∀ n (q : processor) (c : processor), PC n q = InitiatorForSend → TODO n q c = true → Lentil.enabled (SelectShootdownCpu.ext.tr _ _ _ _ _ _ _ q c th) (e (i + n)) := by
      intro n q c hg1 hg2
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, hg1, hg2, rfl⟩
    have enExitS : ∀ n (q : processor) , PC n q = InitiatorForSend → (∀ c, TODO n q c = false) → Lentil.enabled (ExitShootdownCpuLoop.ext.tr _ _ _ _ _ _ _ q th) (e (i + n)) := by
      intro n q hg1 hg2
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, hg1, fun c => Bool.eq_false_iff.mp (hg2 c), rfl⟩
    have enCheckCpu : ∀ n (q : processor) , PC n q = InitiatorCheckCpuPmap → Lentil.enabled (CheckCpuPmap.ext.tr _ _ _ _ _ _ _ q th) (e (i + n)) := by
      intro n q hg1
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact tlb_ex_ite hg1
    have enAcqAL : ∀ n (q : processor) , PC n q = InitiatorLockAction → AL n (CUR n q) = false → Lentil.enabled (AcquireActionLockForCpu.ext.tr _ _ _ _ _ _ _ q th) (e (i + n)) := by
      intro n q hg1 hg2
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, hg1, Bool.eq_false_iff.mp hg2, rfl⟩
    have enSetAN : ∀ n (q : processor) , PC n q = InitiatorSetActionNeeded → Lentil.enabled (SetActionNeeded.ext.tr _ _ _ _ _ _ _ q th) (e (i + n)) := by
      intro n q hg1
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, hg1, rfl⟩
    have enUnlockA : ∀ n (q : processor) , PC n q = InitiatorUnlockAction → Lentil.enabled (UnlockActionForCpu.ext.tr _ _ _ _ _ _ _ q th) (e (i + n)) := by
      intro n q hg1
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, hg1, rfl⟩
    have enIntr : ∀ n (q : processor) , PC n q = InitiatorInterrupt → Lentil.enabled (InterruptCpu.ext.tr _ _ _ _ _ _ _ q th) (e (i + n)) := by
      intro n q hg1
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, hg1, rfl⟩
    have enWaitC : ∀ n (q : processor) (c : processor), PC n q = InitiatorWaitForQuiescence → TODO n q c = true → (ACT n c = false ∨ UP n c ≠ WP n q) → Lentil.enabled (WaitForCpuQuiescence.ext.tr _ _ _ _ _ _ _ q c th) (e (i + n)) := by
      intro n q c hg1 hg2 hg3
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, hg1, hg2, hg3.imp Bool.eq_false_iff.mp id, rfl⟩
    have enExitQ : ∀ n (q : processor) , PC n q = InitiatorWaitForQuiescence → (∀ c, TODO n q c = false) → Lentil.enabled (ExitQuiescenceLoop.ext.tr _ _ _ _ _ _ _ q th) (e (i + n)) := by
      intro n q hg1 hg2
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, hg1, fun c => Bool.eq_false_iff.mp (hg2 c), rfl⟩
    have enUpdate : ∀ n (q : processor) (pe : pageEntry), PC n q = InitiatorUpdateEntry → Lentil.enabled (UpdatePageEntry.ext.tr _ _ _ _ _ _ _ q pe th) (e (i + n)) := by
      intro n q pe hg1
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, hg1, rfl⟩
    have enMaybe : ∀ n (q : processor) , PC n q = InitiatorMaybeRefreshOwnTlb → Lentil.enabled (MaybeRefreshOwnTlb.ext.tr _ _ _ _ _ _ _ q th) (e (i + n)) := by
      intro n q hg1
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact tlb_ex_ite hg1
    have enUnlockP : ∀ n (q : processor) , PC n q = InitiatorUnlockPmap → Lentil.enabled (UnlockPmap.ext.tr _ _ _ _ _ _ _ q th) (e (i + n)) := by
      intro n q hg1
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, hg1, rfl⟩
    have enReact : ∀ n (q : processor) , PC n q = InitiatorReactivate → Lentil.enabled (ReactivateInitiator.ext.tr _ _ _ _ _ _ _ q th) (e (i + n)) := by
      intro n q hg1
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, hg1, rfl⟩
    have enRCheck : ∀ n (q : processor) , PC n q = ResponderCheck → Lentil.enabled (CheckActionNeeded.ext.tr _ _ _ _ _ _ _ q th) (e (i + n)) := by
      intro n q hg1
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact tlb_ex_ite hg1
    have enRDeact : ∀ n (q : processor) , PC n q = ResponderDeactivate → Lentil.enabled (DeactivateResponder.ext.tr _ _ _ _ _ _ _ q th) (e (i + n)) := by
      intro n q hg1
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, hg1, rfl⟩
    have enAcqRL : ∀ n (q : processor) , PC n q = ResponderLockAction → PL n (UP n q) = false → Lentil.enabled (AcquireResponderActionLock.ext.tr _ _ _ _ _ _ _ q th) (e (i + n)) := by
      intro n q hg1 hg2
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, hg1, Bool.eq_false_iff.mp hg2, rfl⟩
    have enRRefresh : ∀ n (q : processor) , PC n q = ResponderRefreshTlb → Lentil.enabled (RefreshTlbFromPmap.ext.tr _ _ _ _ _ _ _ q th) (e (i + n)) := by
      intro n q hg1
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, hg1, rfl⟩
    have enRClear : ∀ n (q : processor) , PC n q = ResponderClearActionNeeded → Lentil.enabled (ClearActionNeeded.ext.tr _ _ _ _ _ _ _ q th) (e (i + n)) := by
      intro n q hg1
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, hg1, rfl⟩
    have enRUnlock : ∀ n (q : processor) , PC n q = ResponderUnlockAction → Lentil.enabled (UnlockResponderAction.ext.tr _ _ _ _ _ _ _ q th) (e (i + n)) := by
      intro n q hg1
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, hg1, rfl⟩
    have enRReact : ∀ n (q : processor) , PC n q = ResponderReactivate → Lentil.enabled (ReactivateResponder.ext.tr _ _ _ _ _ _ _ q th) (e (i + n)) := by
      intro n q hg1
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, hg1, rfl⟩
    have H : TlbHyps PC UP WP CUR TODO AN INTR ACT AL PL By En := {
      step := by
        intro n
        have h0 := hNext n
        simp only [Lentil.action_pred, NextStep, NextTr] at h0
        obtain ⟨label, h0⟩ := h0
        cases label
        case BootProcessor q m =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inl (⟨m, h0⟩))⟩
        case MainCheckTlb q =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inl (h0)))⟩
        case ChooseInitiator q =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inl (h0))))⟩
        case SkipInitiator q =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inl (h0)))))⟩
        case HandleInterrupt q =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h0))))))⟩
        case BeginShootdown q m =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨m, h0⟩)))))))⟩
        case AcquirePmapLock q =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h0))))))))⟩
        case SelectShootdownCpu q cpu =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨cpu, h0⟩)))))))))⟩
        case ExitShootdownCpuLoop q =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h0))))))))))⟩
        case CheckCpuPmap q =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h0)))))))))))⟩
        case AcquireActionLockForCpu q =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h0))))))))))))⟩
        case SetActionNeeded q =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h0)))))))))))))⟩
        case UnlockActionForCpu q =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h0))))))))))))))⟩
        case InterruptCpu q =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h0)))))))))))))))⟩
        case WaitForCpuQuiescence q cpu =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨cpu, h0⟩))))))))))))))))⟩
        case ExitQuiescenceLoop q =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h0)))))))))))))))))⟩
        case UpdatePageEntry q pe =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨pe, h0⟩))))))))))))))))))⟩
        case MaybeRefreshOwnTlb q =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h0)))))))))))))))))))⟩
        case UnlockPmap q =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h0))))))))))))))))))))⟩
        case ReactivateInitiator q =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h0)))))))))))))))))))))⟩
        case CheckActionNeeded q =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h0))))))))))))))))))))))⟩
        case DeactivateResponder q =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h0)))))))))))))))))))))))⟩
        case AcquireResponderActionLock q =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h0))))))))))))))))))))))))⟩
        case RefreshTlbFromPmap q =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h0)))))))))))))))))))))))))⟩
        case ClearActionNeeded q =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h0))))))))))))))))))))))))))⟩
        case UnlockResponderAction q =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h0)))))))))))))))))))))))))))⟩
        case ReactivateResponder q =>
          dsimp only at h0
          exact ⟨q, conv q n (by simp only [By, Grp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((h0))))))))))))))))))))))))))))⟩
      byStep := fun q n h => conv q n h
      wf := by
        intro q k hen
        obtain ⟨j, hj⟩ := (hFair q).1 k (fun j => by
          have h2 := hen j
          simp only [En] at h2
          rw [show i + (k + j) = i + k + j by omega] at h2
          exact h2)
        refine ⟨j, ?_⟩
        simp only [By]
        rw [show i + (k + j) = i + k + j by omega]
        exact hj
      enUncond := by
        intro q n hu
        simp only [En, Grp, Lentil.enabled, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]
        unfold tlbUncond at hu
        rcases hu with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
        · obtain ⟨s', hs⟩ := enMainCheckTlb n q h
          exact ⟨s', Or.inr (Or.inl (hs))⟩
        · obtain ⟨s', hs⟩ := enChoose n q h
          exact ⟨s', Or.inr (Or.inr (Or.inl (hs)))⟩
        · obtain ⟨s', hs⟩ := enHandle n q h
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hs)))))⟩
        · obtain ⟨s', hs⟩ := enBegin n q default h
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨default, hs⟩))))))⟩
        · by_cases hex : ∃ c, TODO n q c = true
          · obtain ⟨c, hc⟩ := hex
            obtain ⟨s', hs⟩ := enSelect n q c h hc
            exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨c, hs⟩))))))))⟩
          · have hall : ∀ c, TODO n q c = false := fun c => by
              cases hcc : TODO n q c with
              | false => rfl
              | true => exact absurd ⟨c, hcc⟩ hex
            obtain ⟨s', hs⟩ := enExitS n q h hall
            exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hs)))))))))⟩
        · obtain ⟨s', hs⟩ := enCheckCpu n q h
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hs))))))))))⟩
        · obtain ⟨s', hs⟩ := enSetAN n q h
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hs))))))))))))⟩
        · obtain ⟨s', hs⟩ := enUnlockA n q h
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hs)))))))))))))⟩
        · obtain ⟨s', hs⟩ := enIntr n q h
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hs))))))))))))))⟩
        · obtain ⟨s', hs⟩ := enUpdate n q default h
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨default, hs⟩)))))))))))))))))⟩
        · obtain ⟨s', hs⟩ := enMaybe n q h
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hs))))))))))))))))))⟩
        · obtain ⟨s', hs⟩ := enUnlockP n q h
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hs)))))))))))))))))))⟩
        · obtain ⟨s', hs⟩ := enReact n q h
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hs))))))))))))))))))))⟩
        · obtain ⟨s', hs⟩ := enRCheck n q h
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hs)))))))))))))))))))))⟩
        · obtain ⟨s', hs⟩ := enRDeact n q h
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hs))))))))))))))))))))))⟩
        · obtain ⟨s', hs⟩ := enRRefresh n q h
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hs))))))))))))))))))))))))⟩
        · obtain ⟨s', hs⟩ := enRClear n q h
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hs)))))))))))))))))))))))))⟩
        · obtain ⟨s', hs⟩ := enRUnlock n q h
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hs))))))))))))))))))))))))))⟩
        · obtain ⟨s', hs⟩ := enRReact n q h
          exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((hs)))))))))))))))))))))))))))⟩
      enLockAction := by
        intro q n h1 h2
        simp only [En, Grp, Lentil.enabled, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]
        obtain ⟨s', hs⟩ := enAcqAL n q h1 h2
        exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hs)))))))))))⟩
      enWait := by
        intro q n c h1 h2 h3
        simp only [En, Grp, Lentil.enabled, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]
        obtain ⟨s', hs⟩ := enWaitC n q c h1 h2 h3
        exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨c, hs⟩)))))))))))))))⟩
      enExit := by
        intro q n h1 h2
        simp only [En, Grp, Lentil.enabled, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]
        obtain ⟨s', hs⟩ := enExitQ n q h1 h2
        exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hs))))))))))))))))⟩
      sfBoot := by
        intro q k hprem
        obtain ⟨j, m, hm⟩ := (hFair q).2.1 k (fun j => by
          obtain ⟨j', hj1, m, hj2⟩ := hprem j
          obtain ⟨s', hs⟩ := enBoot (k + j + j') q m hj1 hj2
          exact ⟨j', s', m, by rw [show i + k + j + j' = i + (k + j + j') by omega]; exact hs⟩)
        have h1 := BootProcessor.ext.tr_abstract _ _ _ _ _ _ _ q m th _ _ hm
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        obtain ⟨g1, g2, fpc, -⟩ := h1
        refine ⟨j, ?_⟩
        simp only [PC]
        rw [show i + (k + j + 1) = i + k + j + 1 by omega]
        exact (tlb_fupd fpc).1
      sfLockPmap := by
        intro q k hprem
        obtain ⟨j, hm⟩ := (hFair q).2.2.1 k (fun j => by
          obtain ⟨j', hj1, hj2⟩ := hprem j
          obtain ⟨s', hs⟩ := enAcqPmap (k + j + j') q hj1 hj2
          exact ⟨j', s', by rw [show i + k + j + j' = i + (k + j + j') by omega]; exact hs⟩)
        have h1 := AcquirePmapLock.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ hm
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        obtain ⟨g1, g2, fpc, -⟩ := h1
        refine ⟨j, ?_⟩
        simp only [PC]
        rw [show i + (k + j + 1) = i + k + j + 1 by omega]
        exact (tlb_fupd fpc).1
      sfRespLock := by
        intro q k hprem
        obtain ⟨j, hm⟩ := (hFair q).2.2.2 k (fun j => by
          obtain ⟨j', hj1, hj2⟩ := hprem j
          obtain ⟨s', hs⟩ := enAcqRL (k + j + j') q hj1 hj2
          exact ⟨j', s', by rw [show i + k + j + j' = i + (k + j + j') by omega]; exact hs⟩)
        have h1 := AcquireResponderActionLock.ext.tr_abstract _ _ _ _ _ _ _ q th _ _ hm
        simp only [nextSimp, substateSimp] at h1
        dsimp only [instIsSubStateOfRefl.setIn_overwrite, instIsSubStateOfRefl.getFrom_id] at h1
        simp only [State.mk.injEq] at h1
        obtain ⟨g1, g2, fpc, -⟩ := h1
        refine ⟨j, ?_⟩
        simp only [PC]
        rw [show i + (k + j + 1) = i + k + j + 1 by omega]
        exact (tlb_fupd fpc).1
      invAct := fun k => by
        have h := hInv k
        simp only [Lentil.state_pred, Invariants] at h
        exact h.2.2.1
      invAL := fun k => by
        have h := hInv k
        simp only [Lentil.state_pred, Invariants] at h
        exact h.2.2.2.1
      invPL := fun k => by
        have h := hInv k
        simp only [Lentil.state_pred, Invariants] at h
        exact h.2.2.2.2.2.2.1
      invPLU := fun k => by
        have h := hInv k
        simp only [Lentil.state_pred, Invariants] at h
        exact h.2.2.2.2.2.2.2.1
      invMatch := fun k => by
        have h := hInv k
        simp only [Lentil.state_pred, Invariants] at h
        exact h.2.2.2.2.2.2.2.2.1
      invTodo := fun k => by
        have h := hInv k
        simp only [Lentil.state_pred, Invariants] at h
        exact h.2.2.2.2.2.2.2.2.2.2.1
      invPh2n := fun k => by
        have h := hInv k
        simp only [Lentil.state_pred, Invariants] at h
        exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      invPh2pc := fun k => by
        have h := hInv k
        simp only [Lentil.state_pred, Invariants] at h
        exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      invPh2w := fun k => by
        have h := hInv k
        simp only [Lentil.state_pred, Invariants] at h
        exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      init := by
        obtain ⟨x0, x1, x2, x3, x4, fpc, -⟩ := hI1
        intro p
        exact (congrFun fpc p).symm }
    intro p k
    obtain ⟨j, hj⟩ := tlb_main H p k
    refine ⟨j, ?_⟩
    rw [Nat.add_assoc]
    exact hj

end ivyTLB
