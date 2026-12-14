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
import VeilChain
import ShrinkVCPremises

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

-- lemma module FiniteUpdate
section
theorem finite_point_update {α β : Type} (f : α → β) (b v : β) (p : α)
    (d : ∀ x, Decidable (p = x))
    (h : {x | ¬ f x = b}.Finite) :
    {x | ¬ (@ite β (p = x) (d x) v (f x)) = b}.Finite := by
  apply Set.Finite.subset (h.insert p)
  intro x hx
  by_cases hp : p = x
  · subst hp; exact Set.mem_insert _ _
  · right
    have : (@ite β (p = x) (d x) v (f x)) = f x := @if_neg (p = x) (d x) hp _ _ _
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [this] at hx
    exact hx
end

-- Representation: `active` follows the pc (inactive exactly inside an
-- initiator's shootdown after BeginShootdown, or a responder's critical section).
invariant [active_iff] active P ↔ (pc P = Boot ∨ pc P = MainCheck ∨ pc P = MainChoose ∨ pc P = MainHandleInterrupt ∨ pc P = InitiatorDeactivate ∨ pc P = ResponderCheck ∨ pc P = ResponderDeactivate)

-- Representation: an initiator between AcquirePmapLock and UnlockPmap holds the
-- lock of its writepmap (UnlockPmap's error disjunct).
invariant [plock_held] (pc Q = InitiatorForSend ∨ pc Q = InitiatorCheckCpuPmap ∨ pc Q = InitiatorLockAction ∨ pc Q = InitiatorSetActionNeeded ∨ pc Q = InitiatorUnlockAction ∨ pc Q = InitiatorInterrupt ∨ pc Q = InitiatorWaitForQuiescence ∨ pc Q = InitiatorUpdateEntry ∨ pc Q = InitiatorMaybeRefreshOwnTlb ∨ pc Q = InitiatorUnlockPmap) → plock (writepmap Q)

-- Argument: pmap locks are exclusive (AcquirePmapLock requires the lock free).
invariant [plock_excl] (pc Q1 = InitiatorForSend ∨ pc Q1 = InitiatorCheckCpuPmap ∨ pc Q1 = InitiatorLockAction ∨ pc Q1 = InitiatorSetActionNeeded ∨ pc Q1 = InitiatorUnlockAction ∨ pc Q1 = InitiatorInterrupt ∨ pc Q1 = InitiatorWaitForQuiescence ∨ pc Q1 = InitiatorUpdateEntry ∨ pc Q1 = InitiatorMaybeRefreshOwnTlb ∨ pc Q1 = InitiatorUnlockPmap) ∧ (pc Q2 = InitiatorForSend ∨ pc Q2 = InitiatorCheckCpuPmap ∨ pc Q2 = InitiatorLockAction ∨ pc Q2 = InitiatorSetActionNeeded ∨ pc Q2 = InitiatorUnlockAction ∨ pc Q2 = InitiatorInterrupt ∨ pc Q2 = InitiatorWaitForQuiescence ∨ pc Q2 = InitiatorUpdateEntry ∨ pc Q2 = InitiatorMaybeRefreshOwnTlb ∨ pc Q2 = InitiatorUnlockPmap) ∧ writepmap Q1 = writepmap Q2 → Q1 = Q2

-- Representation: an initiator in SetActionNeeded/UnlockAction holds the
-- action lock of its current cpu (UnlockActionForCpu's error disjunct).
invariant [alock_init_held] (pc Q = InitiatorSetActionNeeded ∨ pc Q = InitiatorUnlockAction) → actionlock (currentcpu Q)

-- Representation: a responder in RefreshTlb..UnlockAction holds its own action
-- lock (UnlockResponderAction's error disjunct).
invariant [alock_resp_held] (pc C = ResponderRefreshTlb ∨ pc C = ResponderClearActionNeeded ∨ pc C = ResponderUnlockAction) → actionlock C

-- Representation: a held action lock has an owner (needed for
-- AcquireResponderActionLock's error disjunct).
invariant [alock_owner] actionlock C → (pc C = ResponderRefreshTlb ∨ pc C = ResponderClearActionNeeded ∨ pc C = ResponderUnlockAction) ∨ ∃ Q, (pc Q = InitiatorSetActionNeeded ∨ pc Q = InitiatorUnlockAction) ∧ currentcpu Q = C

-- Argument: two initiators never hold the same cpu's action lock.
invariant [alock_init_excl] (pc Q1 = InitiatorSetActionNeeded ∨ pc Q1 = InitiatorUnlockAction) ∧ (pc Q2 = InitiatorSetActionNeeded ∨ pc Q2 = InitiatorUnlockAction) ∧ currentcpu Q1 = currentcpu Q2 → Q1 = Q2

-- Representation: after CheckCpuPmap succeeded, the current cpu runs on the pmap
-- being shot down.
invariant [cur_pmap] (pc Q = InitiatorLockAction ∨ pc Q = InitiatorSetActionNeeded ∨ pc Q = InitiatorUnlockAction ∨ pc Q = InitiatorInterrupt) → userpmap (currentcpu Q) = writepmap Q

-- Representation: the current cpu was taken from todo, so it is booted and not
-- the initiator itself.
invariant [cur_booted] (pc Q = InitiatorCheckCpuPmap ∨ pc Q = InitiatorLockAction ∨ pc Q = InitiatorSetActionNeeded ∨ pc Q = InitiatorUnlockAction ∨ pc Q = InitiatorInterrupt) → pc (currentcpu Q) ≠ Boot

invariant [cur_other] (pc Q = InitiatorCheckCpuPmap ∨ pc Q = InitiatorLockAction ∨ pc Q = InitiatorSetActionNeeded ∨ pc Q = InitiatorUnlockAction ∨ pc Q = InitiatorInterrupt) → currentcpu Q ≠ Q

-- Representation: todo rows only name booted other processors.
invariant [todo_booted] todo Q C → pc C ≠ Boot

invariant [todo_other] todo Q C → C ≠ Q

-- Argument: while the initiator handles its current cpu (holding or just having
-- released its action lock, under the pmap lock), that cpu is not in a responder
-- critical section.
invariant [cur_not_resp] (pc Q = InitiatorSetActionNeeded ∨ pc Q = InitiatorUnlockAction ∨ pc Q = InitiatorInterrupt) → (pc (currentcpu Q) ≠ ResponderRefreshTlb ∧ pc (currentcpu Q) ≠ ResponderClearActionNeeded ∧ pc (currentcpu Q) ≠ ResponderUnlockAction)

-- Argument: SetActionNeeded's flag survives until InterruptCpu.
invariant [cur_needed] (pc Q = InitiatorUnlockAction ∨ pc Q = InitiatorInterrupt) → actionneeded (currentcpu Q)

-- Argument (shootdown): every booted cpu C ≠ Q on Q's pmap that Q has already
-- processed in its send loop (or any such cpu once Q is past the loop) has
-- actionneeded set ...
-- components: shootdown
invariant [sent_needed] C ≠ Q ∧ pc C ≠ Boot ∧ userpmap C = writepmap Q ∧ (((pc Q = InitiatorForSend ∨ pc Q = InitiatorCheckCpuPmap ∨ pc Q = InitiatorLockAction ∨ pc Q = InitiatorSetActionNeeded ∨ pc Q = InitiatorUnlockAction ∨ pc Q = InitiatorInterrupt) ∧ ¬ todo Q C ∧ ¬ (currentcpu Q = C ∧ pc Q ≠ InitiatorForSend)) ∨ pc Q = InitiatorWaitForQuiescence ∨ pc Q = InitiatorUpdateEntry ∨ pc Q = InitiatorMaybeRefreshOwnTlb ∨ pc Q = InitiatorUnlockPmap) → actionneeded C

-- ... is not in a responder critical section (it cannot pass ResponderLockAction
-- while Q holds the pmap lock) ...
-- components: shootdown
invariant [sent_noresp] C ≠ Q ∧ pc C ≠ Boot ∧ userpmap C = writepmap Q ∧ (((pc Q = InitiatorForSend ∨ pc Q = InitiatorCheckCpuPmap ∨ pc Q = InitiatorLockAction ∨ pc Q = InitiatorSetActionNeeded ∨ pc Q = InitiatorUnlockAction ∨ pc Q = InitiatorInterrupt) ∧ ¬ todo Q C ∧ ¬ (currentcpu Q = C ∧ pc Q ≠ InitiatorForSend)) ∨ pc Q = InitiatorWaitForQuiescence ∨ pc Q = InitiatorUpdateEntry ∨ pc Q = InitiatorMaybeRefreshOwnTlb ∨ pc Q = InitiatorUnlockPmap) → (pc C ≠ ResponderRefreshTlb ∧ pc C ≠ ResponderClearActionNeeded ∧ pc C ≠ ResponderUnlockAction)

-- ... and either still has its interrupt pending or is already on the responder
-- path that checks actionneeded.
-- components: shootdown
invariant [sent_pending] C ≠ Q ∧ pc C ≠ Boot ∧ userpmap C = writepmap Q ∧ (((pc Q = InitiatorForSend ∨ pc Q = InitiatorCheckCpuPmap ∨ pc Q = InitiatorLockAction ∨ pc Q = InitiatorSetActionNeeded ∨ pc Q = InitiatorUnlockAction ∨ pc Q = InitiatorInterrupt) ∧ ¬ todo Q C ∧ ¬ (currentcpu Q = C ∧ pc Q ≠ InitiatorForSend)) ∨ pc Q = InitiatorWaitForQuiescence ∨ pc Q = InitiatorUpdateEntry ∨ pc Q = InitiatorMaybeRefreshOwnTlb ∨ pc Q = InitiatorUnlockPmap) → (interrupt C ∨ pc C = ResponderCheck ∨ pc C = ResponderDeactivate ∨ pc C = ResponderLockAction ∨ pc C = ResponderReactivate)

-- Argument (quiescence): once Q has waited for C (or is past the wait loop), C
-- is no longer on the path to MainCheck that skips the refresh.
-- components: shootdown
invariant [quiesced] C ≠ Q ∧ pc C ≠ Boot ∧ userpmap C = writepmap Q ∧ ((pc Q = InitiatorWaitForQuiescence ∧ ¬ todo Q C) ∨ pc Q = InitiatorUpdateEntry ∨ pc Q = InitiatorMaybeRefreshOwnTlb ∨ pc Q = InitiatorUnlockPmap) → (pc C ≠ MainCheck ∧ pc C ≠ MainChoose ∧ pc C ≠ InitiatorDeactivate)

-- Argument (TLB): a booted cpu whose TLB is stale is about to refresh it: at
-- RefreshTlb, at its own MaybeRefreshOwnTlb, or committed to the responder path
-- (actionneeded, interrupt pending or already a responder, not past MainCheck).
-- components: shootdown, tlb
invariant [tlb_fresh] pc C ≠ Boot ∧ tlb C ≠ pentry (userpmap C) → (pc C = ResponderRefreshTlb ∨ (pc C = InitiatorMaybeRefreshOwnTlb ∧ userpmap C = writepmap C) ∨ (actionneeded C ∧ pc C ≠ MainCheck ∧ pc C ≠ MainChoose ∧ pc C ≠ InitiatorDeactivate ∧ pc C ≠ ResponderClearActionNeeded ∧ pc C ≠ ResponderUnlockAction ∧ (interrupt C ∨ pc C = ResponderCheck ∨ pc C = ResponderDeactivate ∨ pc C = ResponderLockAction ∨ pc C = ResponderReactivate)))

-- Temporal helper: a locked pmap has an initiator holding it (lock release
-- argument for the strong-fairness stages BootProcessor/AcquirePmapLock/
-- AcquireResponderActionLock).
invariant [plock_owner] plock M → ∃ Q, (pc Q = InitiatorForSend ∨ pc Q = InitiatorCheckCpuPmap ∨ pc Q = InitiatorLockAction ∨ pc Q = InitiatorSetActionNeeded ∨ pc Q = InitiatorUnlockAction ∨ pc Q = InitiatorInterrupt ∨ pc Q = InitiatorWaitForQuiescence ∨ pc Q = InitiatorUpdateEntry ∨ pc Q = InitiatorMaybeRefreshOwnTlb ∨ pc Q = InitiatorUnlockPmap) ∧ writepmap Q = M

-- Temporal helper: at InitiatorLockAction, a held action lock of the current cpu
-- is that cpu's own responder lock (another initiator would hold the same pmap).
invariant [ila_alock_resp] pc Q = InitiatorLockAction ∧ actionlock (currentcpu Q) → (pc (currentcpu Q) = ResponderRefreshTlb ∨ pc (currentcpu Q) = ResponderClearActionNeeded ∨ pc (currentcpu Q) = ResponderUnlockAction)

derive [ila_alock_resp] from [alock_owner, cur_pmap, plock_excl]

-- Temporal helper: all processors start at Boot and a step boots at most one,
-- so finitely many have left Boot; this bounds every todo row (loop ranks).
invariant [booted_finite] Set.Finite {x : processor | pc x ≠ Boot}
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- lemma module TlbCount
section
/-- Number of `true` entries of a Bool-valued row (0 if infinitely many). -/
noncomputable def rowCount {α : Type} (f : α → Bool) : Nat :=
  @dite _ ({y | f y = true}.Finite) (Classical.propDecidable _) (fun h => h.toFinset.card) (fun _ => 0)

theorem rowCount_congr {α : Type} (f g : α → Bool) (h : ∀ y, f y = g y) : rowCount f = rowCount g := by
  have : f = g := funext h
  subst this
  rfl

theorem rowCount_clear_lt {α : Type} (f g : α → Bool) (w : α) (hfin : {y | f y = true}.Finite)
    (hw : f w = true) (h : ∀ y, g y = true → f y = true) (hg : g w = false) :
    rowCount g < rowCount f := by
  have hsub : {y | g y = true} ⊂ {y | f y = true} := by
    refine ⟨fun y hy => h y hy, fun hs => ?_⟩
    have := hs (show w ∈ {y | f y = true} from hw)
    simp only [Set.mem_setOf_eq] at this
    rw [hg] at this
    exact Bool.false_ne_true this
  have hgfin : {y | g y = true}.Finite := hfin.subset hsub.1
  unfold rowCount
  rw [dif_pos hfin, dif_pos hgfin]
  exact Finset.card_lt_card ((Set.Finite.toFinset_ssubset_toFinset (hs := hgfin) (ht := hfin)).mpr hsub)

theorem rowCount_zero {α : Type} (f : α → Bool) (hfin : {y | f y = true}.Finite)
    (h0 : rowCount f = 0) (y : α) : f y = false := by
  unfold rowCount at h0
  rw [dif_pos hfin] at h0
  have hemp : hfin.toFinset = ∅ := Finset.card_eq_zero.mp h0
  cases hy : f y with
  | false => rfl
  | true =>
    have hmem : y ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr hy
    rw [hemp] at hmem
    exact absurd hmem (Finset.notMem_empty y)
end

-- lemma module TlbStages
section
-- Interfaces of the NonStarvation proof (statements only; each proof is in its own module).
-- LOOP(q) := pc q ∈ {InitiatorForSend, InitiatorCheckCpuPmap, InitiatorLockAction,
--                    InitiatorSetActionNeeded, InitiatorUnlockAction, InitiatorInterrupt}.

-- An initiator at InitiatorUnlockPmap releases its pmap lock.
veil_temporal_lemma iupRelease (q : processor) (m : pmap) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor q · ∨ MainCheckTlb q ∨ ChooseInitiator q ∨ SkipInitiator q
        ∨ HandleInterrupt q ∨ BeginShootdown q · ∨ AcquirePmapLock q
        ∨ SelectShootdownCpu q · ∨ ExitShootdownCpuLoop q ∨ CheckCpuPmap q
        ∨ AcquireActionLockForCpu q ∨ SetActionNeeded q ∨ UnlockActionForCpu q
        ∨ InterruptCpu q ∨ WaitForCpuQuiescence q · ∨ ExitQuiescenceLoop q
        ∨ UpdatePageEntry q · ∨ MaybeRefreshOwnTlb q ∨ UnlockPmap q ∨ ReactivateInitiator q
        ∨ CheckActionNeeded q ∨ DeactivateResponder q ∨ AcquireResponderActionLock q
        ∨ RefreshTlbFromPmap q ∨ ClearActionNeeded q ∨ UnlockResponderAction q
        ∨ ReactivateResponder q)) |-tl-
    (⌜ pc q = InitiatorUnlockPmap ∧ writepmap q = m ⌝ ↝ ⌜ ¬ plock m ⌝)

-- InitiatorUpdateEntry / InitiatorMaybeRefreshOwnTlb lead to InitiatorUnlockPmap (writepmap is stable).
veil_temporal_lemma tailProgress (q : processor) (m : pmap) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor q · ∨ MainCheckTlb q ∨ ChooseInitiator q ∨ SkipInitiator q
        ∨ HandleInterrupt q ∨ BeginShootdown q · ∨ AcquirePmapLock q
        ∨ SelectShootdownCpu q · ∨ ExitShootdownCpuLoop q ∨ CheckCpuPmap q
        ∨ AcquireActionLockForCpu q ∨ SetActionNeeded q ∨ UnlockActionForCpu q
        ∨ InterruptCpu q ∨ WaitForCpuQuiescence q · ∨ ExitQuiescenceLoop q
        ∨ UpdatePageEntry q · ∨ MaybeRefreshOwnTlb q ∨ UnlockPmap q ∨ ReactivateInitiator q
        ∨ CheckActionNeeded q ∨ DeactivateResponder q ∨ AcquireResponderActionLock q
        ∨ RefreshTlbFromPmap q ∨ ClearActionNeeded q ∨ UnlockResponderAction q
        ∨ ReactivateResponder q)) |-tl-
    (⌜ (pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb) ∧ writepmap q = m ⌝ ↝ ⌜ pc q = InitiatorUnlockPmap ∧ writepmap q = m ⌝)

-- The quiescence wait terminates.
veil_temporal_lemma iwqProgress (q : processor) (m : pmap) :
    (□ ⟨NextStep⟩ ∧ (∀ p : processor, 𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p
        ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p
        ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p
        ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p
        ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p
        ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p
        ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p
        ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p
        ∨ ReactivateResponder p)) ∧
      □ ⌜ active_iff ⌝ ∧ □ ⌜ plock_held ⌝ ∧ □ ⌜ todo_booted ⌝ ∧ □ ⌜ todo_other ⌝ ∧ □ ⌜ sent_needed ⌝ ∧ □ ⌜ sent_noresp ⌝ ∧ □ ⌜ sent_pending ⌝ ∧ □ ⌜ booted_finite ⌝) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ↝ ⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝)

-- The send loop terminates.
veil_temporal_lemma loopProgress (q : processor) (m : pmap) :
    (□ ⟨NextStep⟩ ∧ (∀ p : processor, 𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p
        ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p
        ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p
        ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p
        ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p
        ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p
        ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p
        ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p
        ∨ ReactivateResponder p)) ∧
      □ ⌜ plock_held ⌝ ∧ □ ⌜ plock_excl ⌝ ∧ □ ⌜ cur_pmap ⌝ ∧ □ ⌜ cur_booted ⌝ ∧ □ ⌜ cur_other ⌝ ∧ □ ⌜ todo_booted ⌝ ∧ □ ⌜ todo_other ⌝ ∧ □ ⌜ alock_resp_held ⌝ ∧ □ ⌜ ila_alock_resp ⌝ ∧ □ ⌜ booted_finite ⌝) |-tl-
    (⌜ (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) ∧ writepmap q = m ⌝ ↝ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝)

-- Every pmap lock is eventually released.
veil_temporal_lemma lockRelease (m : pmap) :
    (□ ⟨NextStep⟩ ∧ (∀ p : processor, 𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p
        ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p
        ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p
        ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p
        ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p
        ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p
        ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p
        ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p
        ∨ ReactivateResponder p)) ∧ □ ⌜ plock_owner ⌝ ∧
      (∀ q : processor, ∀ m' : pmap, ⌜ (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) ∧ writepmap q = m' ⌝ ↝ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m' ⌝) ∧
      (∀ q : processor, ∀ m' : pmap, ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m' ⌝ ↝ ⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m' ⌝)) |-tl-
    (⌜ plock m ⌝ ↝ ⌜ ¬ plock m ⌝)

-- NonStarvation for one processor, from the lock-release and initiator-progress facts.
veil_temporal_lemma mainProgress (p : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p
        ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p
        ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p
        ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p
        ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p
        ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p
        ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p
        ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p
        ∨ ReactivateResponder p) ∧
      𝒮ℱ (BootProcessor p) ∧ 𝒮ℱ (AcquirePmapLock p) ∧ 𝒮ℱ (AcquireResponderActionLock p) ∧
      (∀ m : pmap, ⌜ plock m ⌝ ↝ ⌜ ¬ plock m ⌝) ∧
      (∀ m : pmap, ⌜ (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt) ∧ writepmap p = m ⌝ ↝ ⌜ pc p = InitiatorWaitForQuiescence ∧ writepmap p = m ⌝) ∧
      (∀ m : pmap, ⌜ pc p = InitiatorWaitForQuiescence ∧ writepmap p = m ⌝ ↝ ⌜ pc p = InitiatorUpdateEntry ∧ writepmap p = m ⌝)) |-tl-
    (□ ◇ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝)
end

-- lemma module TlbPfIup
section
prove_veil_temporal_lemma iupRelease := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)
end

-- lemma module TlbMainTail
section
veil_temporal_lemma tailStep1 (q : processor) (m : pmap) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor q · ∨ MainCheckTlb q ∨ ChooseInitiator q ∨ SkipInitiator q
        ∨ HandleInterrupt q ∨ BeginShootdown q · ∨ AcquirePmapLock q
        ∨ SelectShootdownCpu q · ∨ ExitShootdownCpuLoop q ∨ CheckCpuPmap q
        ∨ AcquireActionLockForCpu q ∨ SetActionNeeded q ∨ UnlockActionForCpu q
        ∨ InterruptCpu q ∨ WaitForCpuQuiescence q · ∨ ExitQuiescenceLoop q
        ∨ UpdatePageEntry q · ∨ MaybeRefreshOwnTlb q ∨ UnlockPmap q ∨ ReactivateInitiator q
        ∨ CheckActionNeeded q ∨ DeactivateResponder q ∨ AcquireResponderActionLock q
        ∨ RefreshTlbFromPmap q ∨ ClearActionNeeded q ∨ UnlockResponderAction q
        ∨ ReactivateResponder q)) |-tl-
    (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ↝ ⌜ pc q = InitiatorMaybeRefreshOwnTlb ∧ writepmap q = m ⌝) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)

veil_temporal_lemma tailStep2 (q : processor) (m : pmap) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor q · ∨ MainCheckTlb q ∨ ChooseInitiator q ∨ SkipInitiator q
        ∨ HandleInterrupt q ∨ BeginShootdown q · ∨ AcquirePmapLock q
        ∨ SelectShootdownCpu q · ∨ ExitShootdownCpuLoop q ∨ CheckCpuPmap q
        ∨ AcquireActionLockForCpu q ∨ SetActionNeeded q ∨ UnlockActionForCpu q
        ∨ InterruptCpu q ∨ WaitForCpuQuiescence q · ∨ ExitQuiescenceLoop q
        ∨ UpdatePageEntry q · ∨ MaybeRefreshOwnTlb q ∨ UnlockPmap q ∨ ReactivateInitiator q
        ∨ CheckActionNeeded q ∨ DeactivateResponder q ∨ AcquireResponderActionLock q
        ∨ RefreshTlbFromPmap q ∨ ClearActionNeeded q ∨ UnlockResponderAction q
        ∨ ReactivateResponder q)) |-tl-
    (⌜ pc q = InitiatorMaybeRefreshOwnTlb ∧ writepmap q = m ⌝ ↝ ⌜ pc q = InitiatorUnlockPmap ∧ writepmap q = m ⌝) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)
end

-- lemma module TlbPfTail
section
prove_veil_temporal_lemma tailProgress := by
  tstart hNext hW
  thave_veil_temporal_lemma h1 := tailStep1 q m ⟨hNext, hW⟩
  thave_veil_temporal_lemma h2 := tailStep2 q m ⟨hNext, hW⟩
  thave hsplit : ⌜ (pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb) ∧ writepmap q = m ⌝ ⇒
      (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨ ⌜ pc q = InitiatorMaybeRefreshOwnTlb ∧ writepmap q = m ⌝) by
    tclear hNext hW h1 h2
    tmonotone
    unveil_temporal
    grind
  tapply Lentil.leads_to_conseq_lhs hsplit
  tapply Lentil.leads_to_or_lhs'
  tsplit_ands
  · tapply Lentil.leads_to_trans h1 h2
  · tassumption
end

-- lemma module TlbLoopSimple
section
set_option maxHeartbeats 5000000 in
veil_temporal_lemma loopStInt (q : processor) (m : pmap) (g : processor → Bool) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor q · ∨ MainCheckTlb q ∨ ChooseInitiator q ∨ SkipInitiator q
        ∨ HandleInterrupt q ∨ BeginShootdown q · ∨ AcquirePmapLock q
        ∨ SelectShootdownCpu q · ∨ ExitShootdownCpuLoop q ∨ CheckCpuPmap q
        ∨ AcquireActionLockForCpu q ∨ SetActionNeeded q ∨ UnlockActionForCpu q
        ∨ InterruptCpu q ∨ WaitForCpuQuiescence q · ∨ ExitQuiescenceLoop q
        ∨ UpdatePageEntry q · ∨ MaybeRefreshOwnTlb q ∨ UnlockPmap q ∨ ReactivateInitiator q
        ∨ CheckActionNeeded q ∨ DeactivateResponder q ∨ AcquireResponderActionLock q
        ∨ RefreshTlbFromPmap q ∨ ClearActionNeeded q ∨ UnlockResponderAction q
        ∨ ReactivateResponder q)) |-tl-
    (⌜ pc q = InitiatorInterrupt ∧ writepmap q = m ∧ todo q = g ⌝ ↝ ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ todo q = g ⌝) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)
end

-- lemma module TlbPfRel
section
prove_veil_temporal_lemma lockRelease := by
  tstart hNext hAll hOwner hLoop hIwq
  thave key : ∀ q : processor, ⌜ ((pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) ∨ pc q = InitiatorWaitForQuiescence ∨ pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb ∨ pc q = InitiatorUnlockPmap) ∧ writepmap q = m ⌝ ↝ ⌜ ¬ plock m ⌝ by
    tintro q
    thave hq := hAll q
    thave hL := hLoop q m
    thave hI := hIwq q m
    tclear hAll hLoop hIwq hOwner
    thave_veil_temporal_lemma r1 := iupRelease q m ⟨hNext, hq⟩
    thave_veil_temporal_lemma t1 := tailProgress q m ⟨hNext, hq⟩
    thave r2 : ⌜ (pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb) ∧ writepmap q = m ⌝ ↝ ⌜ ¬ plock m ⌝ by
      tapply Lentil.leads_to_trans t1 r1
    thave i1 : ⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ⇒ ⌜ (pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb) ∧ writepmap q = m ⌝ by
      tclear hNext hq hL hI r1 t1 r2
      tmonotone
      unveil_temporal
      all_goals grind
    thave r3 : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ↝ ⌜ ¬ plock m ⌝ by
      tapply Lentil.leads_to_trans hI
      tapply Lentil.leads_to_conseq_lhs i1 r2
    thave r4 : ⌜ (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) ∧ writepmap q = m ⌝ ↝ ⌜ ¬ plock m ⌝ by
      tapply Lentil.leads_to_trans hL r3
    thave cover : ⌜ ((pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) ∨ pc q = InitiatorWaitForQuiescence ∨ pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb ∨ pc q = InitiatorUnlockPmap) ∧ writepmap q = m ⌝ ⇒
        (⌜ (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) ∧ writepmap q = m ⌝ ∨
          (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ∨
           (⌜ (pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb) ∧ writepmap q = m ⌝ ∨
            ⌜ pc q = InitiatorUnlockPmap ∧ writepmap q = m ⌝))) by
      tclear hNext hq hL hI r1 t1 r2 r3 r4 i1
      tmonotone
      unveil_temporal
      all_goals grind
    tapply Lentil.leads_to_conseq_lhs cover
    tapply Lentil.leads_to_or_lhs'
    tsplit_ands
    · tassumption
    · tapply Lentil.leads_to_or_lhs'
      tsplit_ands
      · tassumption
      · tapply Lentil.leads_to_or_lhs'
        tsplit_ands
        · tassumption
        · tassumption
  thave cover : ⌜ plock m ⌝ ⇒ ∃ q : processor, ⌜ ((pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) ∨ pc q = InitiatorWaitForQuiescence ∨ pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb ∨ pc q = InitiatorUnlockPmap) ∧ writepmap q = m ⌝ by
    tclear hNext hAll hLoop hIwq key
    tmonotone
    unveil_temporal
    all_goals grind
  tapply Lentil.leads_to_conseq_lhs cover
  tapply Lentil.leads_to_exists_lhs' key
end

-- lemma module TlbLoopSimple2
section
set_option maxHeartbeats 5000000 in
veil_temporal_lemma loopStUA (q : processor) (m : pmap) (g : processor → Bool) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor q · ∨ MainCheckTlb q ∨ ChooseInitiator q ∨ SkipInitiator q
        ∨ HandleInterrupt q ∨ BeginShootdown q · ∨ AcquirePmapLock q
        ∨ SelectShootdownCpu q · ∨ ExitShootdownCpuLoop q ∨ CheckCpuPmap q
        ∨ AcquireActionLockForCpu q ∨ SetActionNeeded q ∨ UnlockActionForCpu q
        ∨ InterruptCpu q ∨ WaitForCpuQuiescence q · ∨ ExitQuiescenceLoop q
        ∨ UpdatePageEntry q · ∨ MaybeRefreshOwnTlb q ∨ UnlockPmap q ∨ ReactivateInitiator q
        ∨ CheckActionNeeded q ∨ DeactivateResponder q ∨ AcquireResponderActionLock q
        ∨ RefreshTlbFromPmap q ∨ ClearActionNeeded q ∨ UnlockResponderAction q
        ∨ ReactivateResponder q)) |-tl-
    (⌜ pc q = InitiatorUnlockAction ∧ writepmap q = m ∧ todo q = g ⌝ ↝ ⌜ pc q = InitiatorInterrupt ∧ writepmap q = m ∧ todo q = g ⌝) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)

set_option maxHeartbeats 5000000 in
veil_temporal_lemma loopStSAN (q : processor) (m : pmap) (g : processor → Bool) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor q · ∨ MainCheckTlb q ∨ ChooseInitiator q ∨ SkipInitiator q
        ∨ HandleInterrupt q ∨ BeginShootdown q · ∨ AcquirePmapLock q
        ∨ SelectShootdownCpu q · ∨ ExitShootdownCpuLoop q ∨ CheckCpuPmap q
        ∨ AcquireActionLockForCpu q ∨ SetActionNeeded q ∨ UnlockActionForCpu q
        ∨ InterruptCpu q ∨ WaitForCpuQuiescence q · ∨ ExitQuiescenceLoop q
        ∨ UpdatePageEntry q · ∨ MaybeRefreshOwnTlb q ∨ UnlockPmap q ∨ ReactivateInitiator q
        ∨ CheckActionNeeded q ∨ DeactivateResponder q ∨ AcquireResponderActionLock q
        ∨ RefreshTlbFromPmap q ∨ ClearActionNeeded q ∨ UnlockResponderAction q
        ∨ ReactivateResponder q)) |-tl-
    (⌜ pc q = InitiatorSetActionNeeded ∧ writepmap q = m ∧ todo q = g ⌝ ↝ ⌜ pc q = InitiatorUnlockAction ∧ writepmap q = m ∧ todo q = g ⌝) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)

set_option maxHeartbeats 5000000 in
veil_temporal_lemma loopStCC (q : processor) (m : pmap) (g : processor → Bool) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor q · ∨ MainCheckTlb q ∨ ChooseInitiator q ∨ SkipInitiator q
        ∨ HandleInterrupt q ∨ BeginShootdown q · ∨ AcquirePmapLock q
        ∨ SelectShootdownCpu q · ∨ ExitShootdownCpuLoop q ∨ CheckCpuPmap q
        ∨ AcquireActionLockForCpu q ∨ SetActionNeeded q ∨ UnlockActionForCpu q
        ∨ InterruptCpu q ∨ WaitForCpuQuiescence q · ∨ ExitQuiescenceLoop q
        ∨ UpdatePageEntry q · ∨ MaybeRefreshOwnTlb q ∨ UnlockPmap q ∨ ReactivateInitiator q
        ∨ CheckActionNeeded q ∨ DeactivateResponder q ∨ AcquireResponderActionLock q
        ∨ RefreshTlbFromPmap q ∨ ClearActionNeeded q ∨ UnlockResponderAction q
        ∨ ReactivateResponder q)) |-tl-
    (⌜ pc q = InitiatorCheckCpuPmap ∧ writepmap q = m ∧ todo q = g ⌝ ↝ ⌜ (pc q = InitiatorLockAction ∨ pc q = InitiatorForSend) ∧ writepmap q = m ∧ todo q = g ⌝) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)
end

-- lemma module TlbLoopLA
section
set_option maxHeartbeats 5000000 in
veil_temporal_lemma loopLAfree (q : processor) (m : pmap) (g : processor → Bool) (c : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor q · ∨ MainCheckTlb q ∨ ChooseInitiator q ∨ SkipInitiator q
        ∨ HandleInterrupt q ∨ BeginShootdown q · ∨ AcquirePmapLock q
        ∨ SelectShootdownCpu q · ∨ ExitShootdownCpuLoop q ∨ CheckCpuPmap q
        ∨ AcquireActionLockForCpu q ∨ SetActionNeeded q ∨ UnlockActionForCpu q
        ∨ InterruptCpu q ∨ WaitForCpuQuiescence q · ∨ ExitQuiescenceLoop q
        ∨ UpdatePageEntry q · ∨ MaybeRefreshOwnTlb q ∨ UnlockPmap q ∨ ReactivateInitiator q
        ∨ CheckActionNeeded q ∨ DeactivateResponder q ∨ AcquireResponderActionLock q
        ∨ RefreshTlbFromPmap q ∨ ClearActionNeeded q ∨ UnlockResponderAction q
        ∨ ReactivateResponder q) ∧ □ ⌜ plock_held ⌝ ∧ □ ⌜ cur_pmap ⌝ ∧ □ ⌜ ila_alock_resp ⌝) |-tl-
    (⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ todo q = g ∧ currentcpu q = c ∧ pc c ≠ ResponderRefreshTlb ∧ pc c ≠ ResponderClearActionNeeded ∧ pc c ≠ ResponderUnlockAction ⌝ ↝ ⌜ pc q = InitiatorSetActionNeeded ∧ writepmap q = m ∧ todo q = g ⌝) := by
  tstart hNext hW hPH hCP hILA
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)

set_option maxHeartbeats 5000000 in
veil_temporal_lemma loopLArrt (q : processor) (m : pmap) (g : processor → Bool) (c : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c
        ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c
        ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c
        ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c
        ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c
        ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c
        ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c
        ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c
        ∨ ReactivateResponder c) ∧ □ ⌜ alock_resp_held ⌝) |-tl-
    (⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ todo q = g ∧ currentcpu q = c ∧ pc c = ResponderRefreshTlb ⌝ ↝ ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ todo q = g ∧ currentcpu q = c ∧ pc c = ResponderClearActionNeeded ⌝) := by
  tstart hNext hW hARH
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)

set_option maxHeartbeats 5000000 in
veil_temporal_lemma loopLArcan (q : processor) (m : pmap) (g : processor → Bool) (c : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c
        ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c
        ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c
        ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c
        ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c
        ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c
        ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c
        ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c
        ∨ ReactivateResponder c) ∧ □ ⌜ alock_resp_held ⌝) |-tl-
    (⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ todo q = g ∧ currentcpu q = c ∧ pc c = ResponderClearActionNeeded ⌝ ↝ ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ todo q = g ∧ currentcpu q = c ∧ pc c = ResponderUnlockAction ⌝) := by
  tstart hNext hW hARH
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)

set_option maxHeartbeats 5000000 in
veil_temporal_lemma loopLArua (q : processor) (m : pmap) (g : processor → Bool) (c : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c
        ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c
        ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c
        ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c
        ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c
        ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c
        ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c
        ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c
        ∨ ReactivateResponder c) ∧ □ ⌜ alock_resp_held ⌝) |-tl-
    (⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ todo q = g ∧ currentcpu q = c ∧ pc c = ResponderUnlockAction ⌝ ↝ ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ todo q = g ∧ currentcpu q = c ∧ pc c = ResponderReactivate ⌝) := by
  tstart hNext hW hARH
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)
end

-- lemma module TlbLoopSend
section
set_option maxHeartbeats 5000000 in
veil_temporal_lemma loopStSend (q : processor) (m : pmap) (g : processor → Bool) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor q · ∨ MainCheckTlb q ∨ ChooseInitiator q ∨ SkipInitiator q
        ∨ HandleInterrupt q ∨ BeginShootdown q · ∨ AcquirePmapLock q
        ∨ SelectShootdownCpu q · ∨ ExitShootdownCpuLoop q ∨ CheckCpuPmap q
        ∨ AcquireActionLockForCpu q ∨ SetActionNeeded q ∨ UnlockActionForCpu q
        ∨ InterruptCpu q ∨ WaitForCpuQuiescence q · ∨ ExitQuiescenceLoop q
        ∨ UpdatePageEntry q · ∨ MaybeRefreshOwnTlb q ∨ UnlockPmap q ∨ ReactivateInitiator q
        ∨ CheckActionNeeded q ∨ DeactivateResponder q ∨ AcquireResponderActionLock q
        ∨ RefreshTlbFromPmap q ∨ ClearActionNeeded q ∨ UnlockResponderAction q
        ∨ ReactivateResponder q)) |-tl-
    (⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ todo q = g ⌝ ↝
      (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ∨
       ⌜ pc q = InitiatorCheckCpuPmap ∧ writepmap q = m ∧ (∀ y, todo q y = true → g y = true) ∧ (∃ w, g w = true ∧ todo q w = false) ⌝)) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)
end

-- lemma module TlbMainBoot
section
veil_temporal_lemma bootStage (p : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒮ℱ (BootProcessor p) ∧ (∀ m : pmap, ⌜ plock m ⌝ ↝ ⌜ ¬ plock m ⌝)) |-tl-
    (⌜ pc p = Boot ⌝ ↝ ⌜ pc p = MainCheck ⌝) := by
  tstart hNext hSF hRel
  thave hR := hRel default
  tclear hRel
  trevert hNext hSF
  tapply Lentil.sf1_original'
  tsplit_ands
  · tclear hR
    tmonotone
    unveil_temporal
    all_goals grind (splits := 60)
  · tclear hR
    tmonotone
    unveil_temporal
    all_goals grind (splits := 60)
  · ttoggle_goal_under_always
    tintro hP
    tby_cases h : ⌜ plock default ⌝
    · treplace hR := Lentil.always_weaken hR
      thave h2 := hR h
      tclear hR h
      tadvance h2
      thave hP0 := Lentil.always_weaken hP
      tclear hP
      tapply Lentil.now_weaken_to_eventually
      unveil_temporal
      grind
    · thave hP0 := Lentil.always_weaken hP
      tclear hP hR
      tapply Lentil.now_weaken_to_eventually
      unveil_temporal
      grind
end

-- lemma module TlbIwqA0
section
set_option maxHeartbeats 10000000 in
veil_temporal_lemma iwqA0 (q : processor) (m : pmap) (f : processor → Bool) (c : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor q · ∨ MainCheckTlb q ∨ ChooseInitiator q ∨ SkipInitiator q
        ∨ HandleInterrupt q ∨ BeginShootdown q · ∨ AcquirePmapLock q
        ∨ SelectShootdownCpu q · ∨ ExitShootdownCpuLoop q ∨ CheckCpuPmap q
        ∨ AcquireActionLockForCpu q ∨ SetActionNeeded q ∨ UnlockActionForCpu q
        ∨ InterruptCpu q ∨ WaitForCpuQuiescence q · ∨ ExitQuiescenceLoop q
        ∨ UpdatePageEntry q · ∨ MaybeRefreshOwnTlb q ∨ UnlockPmap q ∨ ReactivateInitiator q
        ∨ CheckActionNeeded q ∨ DeactivateResponder q ∨ AcquireResponderActionLock q
        ∨ RefreshTlbFromPmap q ∨ ClearActionNeeded q ∨ UnlockResponderAction q
        ∨ ReactivateResponder q) ∧
      □ ⌜ active_iff ⌝ ∧ □ ⌜ plock_held ⌝ ∧ □ ⌜ todo_booted ⌝) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ (userpmap c ≠ m ∨ pc c = ResponderLockAction) ⌝ ↝
     ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝) := by
  tstart hNext hq hAI hPH hTB
  trevert hNext hq
  tapply Lentil.wf1_original'
  tsplit_ands
  · tclear hAI
    tmonotone
    unveil_temporal
    rcases h_1 with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1
    all_goals grind
  · tclear hAI hPH hTB
    tmonotone
    unveil_temporal
    all_goals grind
  · tclear hPH hTB
    tmonotone
    unveil_temporal
    all_goals grind
end

-- lemma module TlbLoopLA2
section
set_option maxHeartbeats 5000000 in
veil_temporal_lemma loopStLA (q : processor) (m : pmap) (g : processor → Bool) :
    (□ ⟨NextStep⟩ ∧ (∀ p : processor, 𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p
        ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p
        ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p
        ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p
        ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p
        ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p
        ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p
        ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p
        ∨ ReactivateResponder p)) ∧
      □ ⌜ plock_held ⌝ ∧ □ ⌜ cur_pmap ⌝ ∧ □ ⌜ ila_alock_resp ⌝ ∧ □ ⌜ alock_resp_held ⌝) |-tl-
    (⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ todo q = g ⌝ ↝ ⌜ pc q = InitiatorSetActionNeeded ∧ writepmap q = m ∧ todo q = g ⌝) := by
  tstart hNext hAll hPH hCP hILA hARH
  thave hCov : ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ todo q = g ⌝ ⇒ ∃ c, ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ todo q = g ∧ currentcpu q = c ⌝ by
    tclear * -
    tmonotone
    unveil_temporal
    all_goals grind
  tapply Lentil.leads_to_conseq_lhs hCov
  tapply Lentil.leads_to_exists_lhs'
  tintro c
  thave hq := hAll q
  thave hc := hAll c
  thave_veil_temporal_lemma hFree := loopLAfree q m g c ⟨hNext, hq, hPH, hCP, hILA⟩
  thave_veil_temporal_lemma hR1 := loopLArrt q m g c ⟨hNext, hc, hARH⟩
  thave_veil_temporal_lemma hR2 := loopLArcan q m g c ⟨hNext, hc, hARH⟩
  thave_veil_temporal_lemma hR3 := loopLArua q m g c ⟨hNext, hc, hARH⟩
  thave i3 : ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ todo q = g ∧ currentcpu q = c ∧ pc c = ResponderReactivate ⌝ ⇒ ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ todo q = g ∧ currentcpu q = c ∧ pc c ≠ ResponderRefreshTlb ∧ pc c ≠ ResponderClearActionNeeded ∧ pc c ≠ ResponderUnlockAction ⌝ by
    tclear * -
    tmonotone
    unveil_temporal
    all_goals grind
  thave hR3a := Lentil.leads_to_conseq_lhs i3 hFree
  thave hR3' := Lentil.leads_to_trans hR3 hR3a
  thave hR2' := Lentil.leads_to_trans hR2 hR3'
  thave hR1' := Lentil.leads_to_trans hR1 hR2'
  thave hCov2 : ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ todo q = g ∧ currentcpu q = c ⌝ ⇒
      (⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ todo q = g ∧ currentcpu q = c ∧ pc c ≠ ResponderRefreshTlb ∧ pc c ≠ ResponderClearActionNeeded ∧ pc c ≠ ResponderUnlockAction ⌝ ∨
       (⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ todo q = g ∧ currentcpu q = c ∧ pc c = ResponderRefreshTlb ⌝ ∨
        (⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ todo q = g ∧ currentcpu q = c ∧ pc c = ResponderClearActionNeeded ⌝ ∨
         ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ todo q = g ∧ currentcpu q = c ∧ pc c = ResponderUnlockAction ⌝))) by
    tclear * -
    tmonotone
    unveil_temporal
    all_goals grind
  tapply Lentil.leads_to_conseq_lhs hCov2
  tapply Lentil.leads_to_or_lhs' hFree
  tapply Lentil.leads_to_or_lhs' hR1'
  tapply Lentil.leads_to_or_lhs' hR2' hR3'
end

-- lemma module TlbMainSf
section
veil_temporal_lemma lockPmapStage (p : processor) (m : pmap) :
    (□ ⟨NextStep⟩ ∧ 𝒮ℱ (AcquirePmapLock p) ∧ (∀ m' : pmap, ⌜ plock m' ⌝ ↝ ⌜ ¬ plock m' ⌝)) |-tl-
    (⌜ pc p = InitiatorLockPmap ∧ writepmap p = m ⌝ ↝ ⌜ pc p = InitiatorForSend ⌝) := by
  tstart hNext hSF hRel
  thave hR := hRel m
  tclear hRel
  trevert hNext hSF
  tapply Lentil.sf1_original'
  tsplit_ands
  · tclear hR
    tmonotone
    unveil_temporal
    all_goals grind (splits := 60)
  · tclear hR
    tmonotone
    unveil_temporal
    all_goals grind (splits := 60)
  · ttoggle_goal_under_always
    tintro hP
    tby_cases h : ⌜ plock m ⌝
    · treplace hR := Lentil.always_weaken hR
      thave h2 := hR h
      tclear hR h
      tadvance h2
      thave hP0 := Lentil.always_weaken hP
      tclear hP
      tapply Lentil.now_weaken_to_eventually
      unveil_temporal
      all_goals grind
    · thave hP0 := Lentil.always_weaken hP
      tclear hP hR
      tapply Lentil.now_weaken_to_eventually
      unveil_temporal
      all_goals grind

veil_temporal_lemma respLockStage (p : processor) (m : pmap) :
    (□ ⟨NextStep⟩ ∧ 𝒮ℱ (AcquireResponderActionLock p) ∧ (∀ m' : pmap, ⌜ plock m' ⌝ ↝ ⌜ ¬ plock m' ⌝)) |-tl-
    (⌜ pc p = ResponderLockAction ∧ userpmap p = m ⌝ ↝ ⌜ pc p = ResponderRefreshTlb ⌝) := by
  tstart hNext hSF hRel
  thave hR := hRel m
  tclear hRel
  trevert hNext hSF
  tapply Lentil.sf1_original'
  tsplit_ands
  · tclear hR
    tmonotone
    unveil_temporal
    all_goals grind (splits := 60)
  · tclear hR
    tmonotone
    unveil_temporal
    all_goals grind (splits := 60)
  · ttoggle_goal_under_always
    tintro hP
    tby_cases h : ⌜ plock m ⌝
    · treplace hR := Lentil.always_weaken hR
      thave h2 := hR h
      tclear hR h
      tadvance h2
      thave hP0 := Lentil.always_weaken hP
      tclear hP
      tapply Lentil.now_weaken_to_eventually
      unveil_temporal
      all_goals grind
    · thave hP0 := Lentil.always_weaken hP
      tclear hP hR
      tapply Lentil.now_weaken_to_eventually
      unveil_temporal
      all_goals grind
end

-- lemma module TlbLoopInner
section
set_option maxHeartbeats 5000000 in
veil_temporal_lemma loopInner (q : processor) (m : pmap) (g : processor → Bool) :
    (□ ⟨NextStep⟩ ∧ (∀ p : processor, 𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p
        ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p
        ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p
        ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p
        ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p
        ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p
        ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p
        ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p
        ∨ ReactivateResponder p)) ∧
      □ ⌜ plock_held ⌝ ∧ □ ⌜ cur_pmap ⌝ ∧ □ ⌜ ila_alock_resp ⌝ ∧ □ ⌜ alock_resp_held ⌝) |-tl-
    (⌜ (pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) ∧ writepmap q = m ∧ todo q = g ⌝ ↝ ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ todo q = g ⌝) := by
  tstart hNext hAll hPH hCP hILA hARH
  thave hq := hAll q
  thave_veil_temporal_lemma hInt := loopStInt q m g ⟨hNext, hq⟩
  thave_veil_temporal_lemma hUA := loopStUA q m g ⟨hNext, hq⟩
  thave_veil_temporal_lemma hSAN := loopStSAN q m g ⟨hNext, hq⟩
  thave_veil_temporal_lemma hCC := loopStCC q m g ⟨hNext, hq⟩
  thave_veil_temporal_lemma hLA := loopStLA q m g ⟨hNext, hAll, hPH, hCP, hILA, hARH⟩
  thave hUA' := Lentil.leads_to_trans hUA hInt
  thave hSAN' := Lentil.leads_to_trans hSAN hUA'
  thave hLA' := Lentil.leads_to_trans hLA hSAN'
  thave sp : ⌜ (pc q = InitiatorLockAction ∨ pc q = InitiatorForSend) ∧ writepmap q = m ∧ todo q = g ⌝ ⇒
      (⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ todo q = g ⌝ ∨ ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ todo q = g ⌝) by
    tclear * -
    tmonotone
    unveil_temporal
    all_goals grind
  thave hLF : ⌜ (pc q = InitiatorLockAction ∨ pc q = InitiatorForSend) ∧ writepmap q = m ∧ todo q = g ⌝ ↝ ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ todo q = g ⌝ by
    tapply Lentil.leads_to_conseq_lhs sp
    tapply Lentil.leads_to_or_lhs' hLA'
    tapply Lentil.leads_to_refl
  thave hCC' := Lentil.leads_to_trans hCC hLF
  thave sp2 : ⌜ (pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) ∧ writepmap q = m ∧ todo q = g ⌝ ⇒
      (⌜ pc q = InitiatorCheckCpuPmap ∧ writepmap q = m ∧ todo q = g ⌝ ∨
       (⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ todo q = g ⌝ ∨
        (⌜ pc q = InitiatorSetActionNeeded ∧ writepmap q = m ∧ todo q = g ⌝ ∨
         (⌜ pc q = InitiatorUnlockAction ∧ writepmap q = m ∧ todo q = g ⌝ ∨
          ⌜ pc q = InitiatorInterrupt ∧ writepmap q = m ∧ todo q = g ⌝)))) by
    tclear * -
    tmonotone
    unveil_temporal
    all_goals grind
  tapply Lentil.leads_to_conseq_lhs sp2
  tapply Lentil.leads_to_or_lhs' hCC'
  tapply Lentil.leads_to_or_lhs' hLA'
  tapply Lentil.leads_to_or_lhs' hSAN'
  tapply Lentil.leads_to_or_lhs' hUA' hInt
end

-- lemma module TlbLoopLat
section
set_option maxHeartbeats 5000000 in
veil_temporal_lemma loopLat (q : processor) (m : pmap) :
    (□ ⟨NextStep⟩ ∧ (∀ p : processor, 𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p
        ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p
        ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p
        ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p
        ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p
        ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p
        ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p
        ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p
        ∨ ReactivateResponder p)) ∧
      □ ⌜ plock_held ⌝ ∧ □ ⌜ cur_pmap ⌝ ∧ □ ⌜ ila_alock_resp ⌝ ∧ □ ⌜ alock_resp_held ⌝ ∧ □ ⌜ todo_booted ⌝ ∧ □ ⌜ booted_finite ⌝) |-tl-
    (∀ k : Nat, ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ rowCount (todo q) = k ⌝ ↝ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝) := by
  tstart hNext hAll hPH hCP hILA hARH hTB hFin
  thave hq := hAll q
  tapply Lentil.leads_to_lattice (show WellFounded (· < ·) from Nat.lt_wfRel.wf)
  tintro k
  thave hCov : ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ rowCount (todo q) = k ⌝ ⇒ ∃ f : processor → Bool, ⌞ {y | f y = true}.Finite ∧ rowCount f = k ⌟ ∧ ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ todo q = f ⌝ by
    tclear * - hTB hFin
    tmonotone
    unveil_temporal
    exact ⟨s.todo q, ⟨hFin.subset (fun y hy => hTB q y hy), h.2.2⟩, h.1, h.2.1, fun _ => rfl⟩
  tapply Lentil.leads_to_conseq_lhs hCov
  tapply Lentil.leads_to_exists_lhs'
  tintro f
  trewrite [← Lentil.leads_to_pure_and_lhs]
  tintro hf
  thave_veil_temporal_lemma hS := loopStSend q m f ⟨hNext, hq⟩
  thave hG : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ↝ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ∨ ∃ d, ⌞ d < k ⌟ ∧ ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ rowCount (todo q) = d ⌝) by
    tapply Lentil.leads_to_of_always_implies
    tclear * -
    tmonotone
    unveil_temporal
    all_goals grind
  thave hX : ⌜ pc q = InitiatorCheckCpuPmap ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ (∃ w, f w = true ∧ todo q w = false) ⌝ ⇒ ∃ g : processor → Bool, ⌞ rowCount g < k ⌟ ∧ ⌜ pc q = InitiatorCheckCpuPmap ∧ writepmap q = m ∧ todo q = g ⌝ by
    tclear * -
    tmonotone
    unveil_temporal
    obtain ⟨h1, h2, h3, w, hw1, hw2⟩ := h
    exact ⟨s.todo q, (by have := rowCount_clear_lt f (s.todo q) w hf.1 hw1 h3 hw2; omega), h1, h2, fun _ => rfl⟩
  thave hY : (∃ g : processor → Bool, ⌞ rowCount g < k ⌟ ∧ ⌜ pc q = InitiatorCheckCpuPmap ∧ writepmap q = m ∧ todo q = g ⌝) ↝ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ∨ ∃ d, ⌞ d < k ⌟ ∧ ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ rowCount (todo q) = d ⌝) by
    tapply Lentil.leads_to_exists_lhs'
    tintro g
    trewrite [← Lentil.leads_to_pure_and_lhs]
    tintro hg
    thave_veil_temporal_lemma hI := loopInner q m g ⟨hNext, hAll, hPH, hCP, hILA, hARH⟩
    thave hI2 : ⌜ pc q = InitiatorCheckCpuPmap ∧ writepmap q = m ∧ todo q = g ⌝ ⇒ ⌜ (pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) ∧ writepmap q = m ∧ todo q = g ⌝ by
      tclear * -
      tmonotone
      unveil_temporal
      all_goals grind
    thave hE : ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ todo q = g ⌝ ⇒ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ∨ ∃ d, ⌞ d < k ⌟ ∧ ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ rowCount (todo q) = d ⌝) by
      tclear * -
      tmonotone
      unveil_temporal
      exact Or.inr ⟨rowCount g, hg, h.1, h.2.1, rowCount_congr _ _ h.2.2⟩
    tapply Lentil.leads_to_conseq hI2 hE hI
  thave hXY := Lentil.leads_to_conseq_lhs hX hY
  thave hGX := Lentil.leads_to_or_lhs' hG hXY
  tapply Lentil.leads_to_trans hS hGX
end

-- lemma module TlbPfLoop
section
set_option maxHeartbeats 5000000 in
prove_veil_temporal_lemma loopProgress := by
  tstart hNext hAll hPH hPX hCP hCB hCO hTB hTO hARH hILA hFin
  thave_veil_temporal_lemma hLat := loopLat q m ⟨hNext, hAll, hPH, hCP, hILA, hARH, hTB, hFin⟩
  thave hFS : ⌜ pc q = InitiatorForSend ∧ writepmap q = m ⌝ ↝ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ by
    thave c1 : ⌜ pc q = InitiatorForSend ∧ writepmap q = m ⌝ ⇒ ∃ k : Nat, ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ rowCount (todo q) = k ⌝ by
      tclear * -
      tmonotone
      unveil_temporal
      exact ⟨_, h.1, h.2, rfl⟩
    tapply Lentil.leads_to_conseq_lhs c1
    tapply Lentil.leads_to_exists_lhs' hLat
  thave hIn : ∀ g : processor → Bool, ⌜ (pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) ∧ writepmap q = m ∧ todo q = g ⌝ ↝ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ by
    tintro g
    thave_veil_temporal_lemma hI := loopInner q m g ⟨hNext, hAll, hPH, hCP, hILA, hARH⟩
    thave c2 : ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ todo q = g ⌝ ⇒ ⌜ pc q = InitiatorForSend ∧ writepmap q = m ⌝ by
      tclear * -
      tmonotone
      unveil_temporal
      all_goals grind
    thave hFS' := Lentil.leads_to_conseq_lhs c2 hFS
    tapply Lentil.leads_to_trans hI hFS'
  thave c3 : ⌜ (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) ∧ writepmap q = m ⌝ ⇒
      (⌜ pc q = InitiatorForSend ∧ writepmap q = m ⌝ ∨ ∃ g : processor → Bool, ⌜ (pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) ∧ writepmap q = m ∧ todo q = g ⌝) by
    tclear * -
    tmonotone
    unveil_temporal
    by_cases hfs : s.pc q = InitiatorForSend
    · exact Or.inl ⟨hfs, h.2⟩
    · exact Or.inr ⟨s.todo q, by grind, h.2, fun _ => rfl⟩
  tapply Lentil.leads_to_conseq_lhs c3
  thave hIn' := Lentil.leads_to_exists_lhs' hIn
  tapply Lentil.leads_to_or_lhs' hFS hIn'
end

-- lemma module TlbIwqA1
section
set_option maxHeartbeats 10000000 in
veil_temporal_lemma iwqA1s (q : processor) (m : pmap) (f : processor → Bool) (c : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c
        ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c
        ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c
        ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c
        ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c
        ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c
        ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c
        ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c
        ∨ ReactivateResponder c)) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderDeactivate ⌝ ↝
     (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝ ∨
      ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ (userpmap c ≠ m ∨ pc c = ResponderLockAction) ⌝)) := by
  tstart hNext hc
  trevert hNext hc
  tapply Lentil.wf1_original'
  tsplit_ands
  · tmonotone
    unveil_temporal
    rcases h_1 with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1
    all_goals grind
  · tmonotone
    unveil_temporal
    all_goals grind
  · tmonotone
    unveil_temporal
    all_goals grind

veil_temporal_lemma iwqA1 (q : processor) (m : pmap) (f : processor → Bool) (c : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c
        ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c
        ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c
        ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c
        ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c
        ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c
        ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c
        ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c
        ∨ ReactivateResponder c) ∧
      (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ (userpmap c ≠ m ∨ pc c = ResponderLockAction) ⌝ ↝
       ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝)) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderDeactivate ⌝ ↝
     ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝) := by
  tstart hNext hc h0
  thave_veil_temporal_lemma h1 := iwqA1s q m f c ⟨hNext, hc⟩
  tapply Lentil.leads_to_trans h1
  tapply Lentil.leads_to_or_lhs'
  tsplit_ands
  · tapply Lentil.leads_to_refl
  · tassumption
end

-- lemma module TlbIwqA2
section
set_option maxHeartbeats 10000000 in
veil_temporal_lemma iwqA2s (q : processor) (m : pmap) (f : processor → Bool) (c : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c
        ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c
        ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c
        ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c
        ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c
        ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c
        ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c
        ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c
        ∨ ReactivateResponder c) ∧ □ ⌜ sent_needed ⌝) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderCheck ⌝ ↝
     (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝ ∨
      ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderDeactivate ⌝)) := by
  tstart hNext hc hSN
  trevert hNext hc
  tapply Lentil.wf1_original'
  tsplit_ands
  · tmonotone
    unveil_temporal
    have hn : s.actionneeded c = true := hSN c q (by grind)
    clear hSN
    rcases h_1 with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1
    all_goals grind
  · tmonotone
    unveil_temporal
    all_goals (have hn : s.actionneeded c = true := hSN c q (by grind))
    all_goals clear hSN
    all_goals grind
  · tclear hSN
    tmonotone
    unveil_temporal
    all_goals grind

veil_temporal_lemma iwqA2 (q : processor) (m : pmap) (f : processor → Bool) (c : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c
        ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c
        ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c
        ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c
        ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c
        ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c
        ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c
        ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c
        ∨ ReactivateResponder c) ∧ □ ⌜ sent_needed ⌝ ∧
      (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderDeactivate ⌝ ↝
       ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝)) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderCheck ⌝ ↝
     ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝) := by
  tstart hNext hc hSN h1
  thave_veil_temporal_lemma h2 := iwqA2s q m f c ⟨hNext, hc, hSN⟩
  tapply Lentil.leads_to_trans h2
  tapply Lentil.leads_to_or_lhs'
  tsplit_ands
  · tapply Lentil.leads_to_refl
  · tassumption

set_option maxHeartbeats 10000000 in
veil_temporal_lemma iwqA3s (q : processor) (m : pmap) (f : processor → Bool) (c : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c
        ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c
        ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c
        ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c
        ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c
        ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c
        ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c
        ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c
        ∨ ReactivateResponder c) ∧ □ ⌜ sent_pending ⌝) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ (pc c = MainHandleInterrupt ∨ pc c = ResponderReactivate) ⌝ ↝
     (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝ ∨
      ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderCheck ⌝)) := by
  tstart hNext hc hSP
  trevert hNext hc
  tapply Lentil.wf1_original'
  tsplit_ands
  · tmonotone
    unveil_temporal
    have hsp := hSP c q (by grind)
    clear hSP
    have hn : s.pc c = MainHandleInterrupt → s.interrupt c = true := fun hm => by
      clear h_1
      grind
    clear hsp
    rcases h_1 with h1|h1|h1|h1|⟨x, hx, hif⟩|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1
    on_goal 5 => split at hif
    all_goals grind (splits := 30)
  · tmonotone
    unveil_temporal
    all_goals (have hsp := hSP c q (by grind))
    all_goals clear hSP
    all_goals grind
  · tclear hSP
    tmonotone
    unveil_temporal
    all_goals grind

veil_temporal_lemma iwqA3 (q : processor) (m : pmap) (f : processor → Bool) (c : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c
        ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c
        ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c
        ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c
        ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c
        ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c
        ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c
        ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c
        ∨ ReactivateResponder c) ∧ □ ⌜ sent_pending ⌝ ∧
      (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderCheck ⌝ ↝
       ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝)) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ (pc c = MainHandleInterrupt ∨ pc c = ResponderReactivate) ⌝ ↝
     ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝) := by
  tstart hNext hc hSP h2
  thave_veil_temporal_lemma h3 := iwqA3s q m f c ⟨hNext, hc, hSP⟩
  tapply Lentil.leads_to_trans h3
  tapply Lentil.leads_to_or_lhs'
  tsplit_ands
  · tapply Lentil.leads_to_refl
  · tassumption
end

-- lemma module TlbMainOwn1
section
veil_temporal_lemma oRR (p : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p
        ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p
        ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p
        ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p
        ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p
        ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p
        ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p
        ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p
        ∨ ReactivateResponder p)) |-tl-
    (⌜ pc p = ResponderRefreshTlb ⌝ ↝ ⌜ pc p = ResponderClearActionNeeded ⌝) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)

veil_temporal_lemma oRD (p : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p
        ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p
        ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p
        ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p
        ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p
        ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p
        ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p
        ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p
        ∨ ReactivateResponder p)) |-tl-
    (⌜ pc p = ResponderDeactivate ⌝ ↝ ⌜ pc p = ResponderLockAction ⌝) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)

veil_temporal_lemma oRC (p : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p
        ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p
        ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p
        ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p
        ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p
        ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p
        ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p
        ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p
        ∨ ReactivateResponder p)) |-tl-
    (⌜ pc p = ResponderCheck ⌝ ↝ ⌜ pc p = ResponderDeactivate ∨ pc p = MainCheck ⌝) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)

veil_temporal_lemma oMH (p : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p
        ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p
        ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p
        ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p
        ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p
        ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p
        ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p
        ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p
        ∨ ReactivateResponder p)) |-tl-
    (⌜ pc p = MainHandleInterrupt ⌝ ↝ ⌜ pc p = ResponderCheck ∨ pc p = MainCheck ⌝) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)

veil_temporal_lemma oRA (p : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p
        ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p
        ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p
        ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p
        ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p
        ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p
        ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p
        ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p
        ∨ ReactivateResponder p)) |-tl-
    (⌜ pc p = ResponderReactivate ⌝ ↝ ⌜ pc p = ResponderCheck ⌝) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)

veil_temporal_lemma oRU (p : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p
        ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p
        ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p
        ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p
        ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p
        ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p
        ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p
        ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p
        ∨ ReactivateResponder p)) |-tl-
    (⌜ pc p = ResponderUnlockAction ⌝ ↝ ⌜ pc p = ResponderReactivate ⌝) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)
end

-- lemma module TlbMainOwn2
section
veil_temporal_lemma oIR (p : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p
        ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p
        ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p
        ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p
        ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p
        ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p
        ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p
        ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p
        ∨ ReactivateResponder p)) |-tl-
    (⌜ pc p = InitiatorReactivate ⌝ ↝ ⌜ pc p = MainHandleInterrupt ⌝) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)

veil_temporal_lemma oIP (p : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p
        ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p
        ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p
        ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p
        ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p
        ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p
        ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p
        ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p
        ∨ ReactivateResponder p)) |-tl-
    (⌜ pc p = InitiatorUnlockPmap ⌝ ↝ ⌜ pc p = InitiatorReactivate ⌝) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)

veil_temporal_lemma oIM (p : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p
        ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p
        ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p
        ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p
        ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p
        ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p
        ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p
        ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p
        ∨ ReactivateResponder p)) |-tl-
    (⌜ pc p = InitiatorMaybeRefreshOwnTlb ⌝ ↝ ⌜ pc p = InitiatorUnlockPmap ⌝) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)

veil_temporal_lemma oIE (p : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p
        ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p
        ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p
        ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p
        ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p
        ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p
        ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p
        ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p
        ∨ ReactivateResponder p)) |-tl-
    (⌜ pc p = InitiatorUpdateEntry ⌝ ↝ ⌜ pc p = InitiatorMaybeRefreshOwnTlb ⌝) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)

veil_temporal_lemma oID (p : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p
        ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p
        ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p
        ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p
        ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p
        ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p
        ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p
        ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p
        ∨ ReactivateResponder p)) |-tl-
    (⌜ pc p = InitiatorDeactivate ⌝ ↝ ⌜ pc p = InitiatorLockPmap ⌝) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)

veil_temporal_lemma oMC (p : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p
        ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p
        ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p
        ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p
        ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p
        ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p
        ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p
        ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p
        ∨ ReactivateResponder p)) |-tl-
    (⌜ pc p = MainChoose ⌝ ↝ ⌜ pc p = InitiatorDeactivate ∨ pc p = MainHandleInterrupt ⌝) := by
  tstart hNext hW
  trevert hNext hW
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind (splits := 60)
end

-- lemma module TlbIwqA4
section
set_option maxHeartbeats 20000000 in
veil_temporal_lemma iwqA4s (q : processor) (m : pmap) (f : processor → Bool) (c : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor q · ∨ MainCheckTlb q ∨ ChooseInitiator q ∨ SkipInitiator q
        ∨ HandleInterrupt q ∨ BeginShootdown q · ∨ AcquirePmapLock q
        ∨ SelectShootdownCpu q · ∨ ExitShootdownCpuLoop q ∨ CheckCpuPmap q
        ∨ AcquireActionLockForCpu q ∨ SetActionNeeded q ∨ UnlockActionForCpu q
        ∨ InterruptCpu q ∨ WaitForCpuQuiescence q · ∨ ExitQuiescenceLoop q
        ∨ UpdatePageEntry q · ∨ MaybeRefreshOwnTlb q ∨ UnlockPmap q ∨ ReactivateInitiator q
        ∨ CheckActionNeeded q ∨ DeactivateResponder q ∨ AcquireResponderActionLock q
        ∨ RefreshTlbFromPmap q ∨ ClearActionNeeded q ∨ UnlockResponderAction q
        ∨ ReactivateResponder q) ∧ □ ⌜ active_iff ⌝) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ (pc c = InitiatorLockPmap ∨ pc c = InitiatorForSend ∨ pc c = InitiatorCheckCpuPmap ∨ pc c = InitiatorLockAction ∨ pc c = InitiatorSetActionNeeded ∨ pc c = InitiatorUnlockAction ∨ pc c = InitiatorInterrupt ∨ pc c = InitiatorWaitForQuiescence ∨ pc c = InitiatorUpdateEntry ∨ pc c = InitiatorMaybeRefreshOwnTlb ∨ pc c = InitiatorUnlockPmap ∨ pc c = InitiatorReactivate) ⌝ ↝
     (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝ ∨
      ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ (pc c = MainHandleInterrupt ∨ pc c = ResponderReactivate) ⌝)) := by
  tstart hNext hq hAI
  trevert hNext hq
  tapply Lentil.wf1_original'
  tsplit_ands
  · tclear hAI
    tmonotone
    unveil_temporal
    rcases h_1 with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1
    all_goals grind (splits := 60)
  · tclear hAI
    tmonotone
    unveil_temporal
    all_goals grind
  · tmonotone
    unveil_temporal
    all_goals (have ha : s.active c ≠ true := by
                 have := hAI c
                 clear hAI
                 grind (splits := 30))
    all_goals clear hAI
    all_goals grind

veil_temporal_lemma iwqA4 (q : processor) (m : pmap) (f : processor → Bool) (c : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor q · ∨ MainCheckTlb q ∨ ChooseInitiator q ∨ SkipInitiator q
        ∨ HandleInterrupt q ∨ BeginShootdown q · ∨ AcquirePmapLock q
        ∨ SelectShootdownCpu q · ∨ ExitShootdownCpuLoop q ∨ CheckCpuPmap q
        ∨ AcquireActionLockForCpu q ∨ SetActionNeeded q ∨ UnlockActionForCpu q
        ∨ InterruptCpu q ∨ WaitForCpuQuiescence q · ∨ ExitQuiescenceLoop q
        ∨ UpdatePageEntry q · ∨ MaybeRefreshOwnTlb q ∨ UnlockPmap q ∨ ReactivateInitiator q
        ∨ CheckActionNeeded q ∨ DeactivateResponder q ∨ AcquireResponderActionLock q
        ∨ RefreshTlbFromPmap q ∨ ClearActionNeeded q ∨ UnlockResponderAction q
        ∨ ReactivateResponder q) ∧ □ ⌜ active_iff ⌝ ∧
      (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ (pc c = MainHandleInterrupt ∨ pc c = ResponderReactivate) ⌝ ↝
       ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝)) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ (pc c = InitiatorLockPmap ∨ pc c = InitiatorForSend ∨ pc c = InitiatorCheckCpuPmap ∨ pc c = InitiatorLockAction ∨ pc c = InitiatorSetActionNeeded ∨ pc c = InitiatorUnlockAction ∨ pc c = InitiatorInterrupt ∨ pc c = InitiatorWaitForQuiescence ∨ pc c = InitiatorUpdateEntry ∨ pc c = InitiatorMaybeRefreshOwnTlb ∨ pc c = InitiatorUnlockPmap ∨ pc c = InitiatorReactivate) ⌝ ↝
     ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝) := by
  tstart hNext hq hAI h3
  thave_veil_temporal_lemma h4 := iwqA4s q m f c ⟨hNext, hq, hAI⟩
  tapply Lentil.leads_to_trans h4
  tapply Lentil.leads_to_or_lhs'
  tsplit_ands
  · tapply Lentil.leads_to_refl
  · tassumption
end

-- lemma module TlbIwqA5
section
set_option maxHeartbeats 10000000 in
veil_temporal_lemma iwqA5s (q : processor) (m : pmap) (f : processor → Bool) (c : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c
        ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c
        ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c
        ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c
        ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c
        ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c
        ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c
        ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c
        ∨ ReactivateResponder c)) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = InitiatorDeactivate ⌝ ↝
     (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝ ∨
      ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ (pc c = InitiatorLockPmap ∨ pc c = InitiatorForSend ∨ pc c = InitiatorCheckCpuPmap ∨ pc c = InitiatorLockAction ∨ pc c = InitiatorSetActionNeeded ∨ pc c = InitiatorUnlockAction ∨ pc c = InitiatorInterrupt ∨ pc c = InitiatorWaitForQuiescence ∨ pc c = InitiatorUpdateEntry ∨ pc c = InitiatorMaybeRefreshOwnTlb ∨ pc c = InitiatorUnlockPmap ∨ pc c = InitiatorReactivate) ⌝)) := by
  tstart hNext hc
  trevert hNext hc
  tapply Lentil.wf1_original'
  tsplit_ands
  · tmonotone
    unveil_temporal
    rcases h_1 with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1
    all_goals grind (splits := 30)
  · tmonotone
    unveil_temporal
    all_goals grind
  · tmonotone
    unveil_temporal
    all_goals grind

veil_temporal_lemma iwqA5 (q : processor) (m : pmap) (f : processor → Bool) (c : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c
        ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c
        ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c
        ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c
        ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c
        ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c
        ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c
        ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c
        ∨ ReactivateResponder c) ∧
      (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ (pc c = InitiatorLockPmap ∨ pc c = InitiatorForSend ∨ pc c = InitiatorCheckCpuPmap ∨ pc c = InitiatorLockAction ∨ pc c = InitiatorSetActionNeeded ∨ pc c = InitiatorUnlockAction ∨ pc c = InitiatorInterrupt ∨ pc c = InitiatorWaitForQuiescence ∨ pc c = InitiatorUpdateEntry ∨ pc c = InitiatorMaybeRefreshOwnTlb ∨ pc c = InitiatorUnlockPmap ∨ pc c = InitiatorReactivate) ⌝ ↝
       ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝)) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = InitiatorDeactivate ⌝ ↝
     ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝) := by
  tstart hNext hc h4
  thave_veil_temporal_lemma h5 := iwqA5s q m f c ⟨hNext, hc⟩
  tapply Lentil.leads_to_trans h5
  tapply Lentil.leads_to_or_lhs'
  tsplit_ands
  · tapply Lentil.leads_to_refl
  · tassumption

set_option maxHeartbeats 10000000 in
veil_temporal_lemma iwqA6s (q : processor) (m : pmap) (f : processor → Bool) (c : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c
        ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c
        ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c
        ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c
        ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c
        ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c
        ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c
        ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c
        ∨ ReactivateResponder c)) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = MainChoose ⌝ ↝
     (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝ ∨
      (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = InitiatorDeactivate ⌝ ∨
       ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ (pc c = MainHandleInterrupt ∨ pc c = ResponderReactivate) ⌝))) := by
  tstart hNext hc
  trevert hNext hc
  tapply Lentil.wf1_original'
  tsplit_ands
  · tmonotone
    unveil_temporal
    rcases h_1 with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1
    all_goals grind (splits := 30)
  · tmonotone
    unveil_temporal
    all_goals grind
  · tmonotone
    unveil_temporal
    all_goals grind

veil_temporal_lemma iwqA6 (q : processor) (m : pmap) (f : processor → Bool) (c : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c
        ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c
        ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c
        ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c
        ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c
        ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c
        ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c
        ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c
        ∨ ReactivateResponder c) ∧
      (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = InitiatorDeactivate ⌝ ↝
       ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝) ∧
      (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ (pc c = MainHandleInterrupt ∨ pc c = ResponderReactivate) ⌝ ↝
       ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝)) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = MainChoose ⌝ ↝
     ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝) := by
  tstart hNext hc h5 h3
  thave_veil_temporal_lemma h6 := iwqA6s q m f c ⟨hNext, hc⟩
  tapply Lentil.leads_to_trans h6
  tapply Lentil.leads_to_or_lhs'
  tsplit_ands
  · tapply Lentil.leads_to_refl
  · tapply Lentil.leads_to_or_lhs'
    tsplit_ands
    · tassumption
    · tassumption

set_option maxHeartbeats 10000000 in
veil_temporal_lemma iwqA7s (q : processor) (m : pmap) (f : processor → Bool) (c : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c
        ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c
        ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c
        ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c
        ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c
        ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c
        ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c
        ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c
        ∨ ReactivateResponder c)) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = MainCheck ⌝ ↝
     (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝ ∨
      ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = MainChoose ⌝)) := by
  tstart hNext hc
  trevert hNext hc
  tapply Lentil.wf1_original'
  tsplit_ands
  · tmonotone
    unveil_temporal
    rcases h_1 with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1
    all_goals grind (splits := 30)
  · tmonotone
    unveil_temporal
    all_goals grind
  · tmonotone
    unveil_temporal
    all_goals grind

veil_temporal_lemma iwqA7 (q : processor) (m : pmap) (f : processor → Bool) (c : processor) :
    (□ ⟨NextStep⟩ ∧ 𝒲ℱ (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c
        ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c
        ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c
        ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c
        ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c
        ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c
        ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c
        ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c
        ∨ ReactivateResponder c) ∧
      (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = MainChoose ⌝ ↝
       ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝)) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = MainCheck ⌝ ↝
     ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝) := by
  tstart hNext hc h6
  thave_veil_temporal_lemma h7 := iwqA7s q m f c ⟨hNext, hc⟩
  tapply Lentil.leads_to_trans h7
  tapply Lentil.leads_to_or_lhs'
  tsplit_ands
  · tapply Lentil.leads_to_refl
  · tassumption
end

-- lemma module TlbPfMain
section
prove_veil_temporal_lemma mainProgress := by
  tstart hNext hW sfB sfL sfR hRel hLoop hIwq
  thave hMC : ⌜ pc p = MainCheck ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    tapply Lentil.leads_to_of_always_implies
    tclear * -
    tmonotone
    unveil_temporal
    all_goals grind
  thave hRC : ⌜ pc p = ResponderClearActionNeeded ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    tapply Lentil.leads_to_of_always_implies
    tclear * -
    tmonotone
    unveil_temporal
    all_goals grind
  thave hBoot : ⌜ pc p = Boot ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    thave_veil_temporal_lemma s := bootStage p ⟨hNext, sfB, hRel⟩
    tapply Lentil.leads_to_trans s hMC
  thave hRR : ⌜ pc p = ResponderRefreshTlb ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    thave_veil_temporal_lemma s := oRR p ⟨hNext, hW⟩
    tapply Lentil.leads_to_trans s hRC
  thave hRLA : ⌜ pc p = ResponderLockAction ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    thave cov : ⌜ pc p = ResponderLockAction ⌝ ⇒ ∃ m : pmap, ⌜ pc p = ResponderLockAction ∧ userpmap p = m ⌝ by
      tclear * -
      tmonotone
      unveil_temporal
      all_goals grind
    tapply Lentil.leads_to_conseq_lhs cov
    tapply Lentil.leads_to_exists_lhs'
    tintro m
    thave_veil_temporal_lemma s := respLockStage p m ⟨hNext, sfR, hRel⟩
    tapply Lentil.leads_to_trans s hRR
  thave hRD : ⌜ pc p = ResponderDeactivate ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    thave_veil_temporal_lemma s := oRD p ⟨hNext, hW⟩
    tapply Lentil.leads_to_trans s hRLA
  thave hRCh : ⌜ pc p = ResponderCheck ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    thave_veil_temporal_lemma s := oRC p ⟨hNext, hW⟩
    thave imp : ⌜ pc p = ResponderDeactivate ∨ pc p = MainCheck ⌝ ⇒ (⌜ pc p = ResponderDeactivate ⌝ ∨ ⌜ pc p = MainCheck ⌝) by
      tclear * -
      tmonotone
      unveil_temporal
      all_goals grind
    thave sp : ⌜ pc p = ResponderDeactivate ∨ pc p = MainCheck ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
      tapply Lentil.leads_to_conseq_lhs imp
      tapply Lentil.leads_to_or_lhs'
      tsplit_ands
      · tassumption
      · tassumption
    tapply Lentil.leads_to_trans s sp
  thave hMH : ⌜ pc p = MainHandleInterrupt ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    thave_veil_temporal_lemma s := oMH p ⟨hNext, hW⟩
    thave imp : ⌜ pc p = ResponderCheck ∨ pc p = MainCheck ⌝ ⇒ (⌜ pc p = ResponderCheck ⌝ ∨ ⌜ pc p = MainCheck ⌝) by
      tclear * -
      tmonotone
      unveil_temporal
      all_goals grind
    thave sp : ⌜ pc p = ResponderCheck ∨ pc p = MainCheck ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
      tapply Lentil.leads_to_conseq_lhs imp
      tapply Lentil.leads_to_or_lhs'
      tsplit_ands
      · tassumption
      · tassumption
    tapply Lentil.leads_to_trans s sp
  thave hRA : ⌜ pc p = ResponderReactivate ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    thave_veil_temporal_lemma s := oRA p ⟨hNext, hW⟩
    tapply Lentil.leads_to_trans s hRCh
  thave hRU : ⌜ pc p = ResponderUnlockAction ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    thave_veil_temporal_lemma s := oRU p ⟨hNext, hW⟩
    tapply Lentil.leads_to_trans s hRA
  thave hIR : ⌜ pc p = InitiatorReactivate ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    thave_veil_temporal_lemma s := oIR p ⟨hNext, hW⟩
    tapply Lentil.leads_to_trans s hMH
  thave hIP : ⌜ pc p = InitiatorUnlockPmap ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    thave_veil_temporal_lemma s := oIP p ⟨hNext, hW⟩
    tapply Lentil.leads_to_trans s hIR
  thave hIM : ⌜ pc p = InitiatorMaybeRefreshOwnTlb ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    thave_veil_temporal_lemma s := oIM p ⟨hNext, hW⟩
    tapply Lentil.leads_to_trans s hIP
  thave hIE : ⌜ pc p = InitiatorUpdateEntry ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    thave_veil_temporal_lemma s := oIE p ⟨hNext, hW⟩
    tapply Lentil.leads_to_trans s hIM
  thave hIW : ⌜ pc p = InitiatorWaitForQuiescence ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    thave cov : ⌜ pc p = InitiatorWaitForQuiescence ⌝ ⇒ ∃ m : pmap, ⌜ pc p = InitiatorWaitForQuiescence ∧ writepmap p = m ⌝ by
      tclear * -
      tmonotone
      unveil_temporal
      all_goals grind
    tapply Lentil.leads_to_conseq_lhs cov
    tapply Lentil.leads_to_exists_lhs'
    tintro m
    thave hI := hIwq m
    thave imp : ⌜ pc p = InitiatorUpdateEntry ∧ writepmap p = m ⌝ ⇒ ⌜ pc p = InitiatorUpdateEntry ⌝ by
      tclear * -
      tmonotone
      unveil_temporal
      all_goals grind
    thave sp : ⌜ pc p = InitiatorUpdateEntry ∧ writepmap p = m ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
      tapply Lentil.leads_to_conseq_lhs imp hIE
    tapply Lentil.leads_to_trans hI sp
  thave hLP : ⌜ (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt) ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    thave cov : ⌜ (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt) ⌝ ⇒ ∃ m : pmap, ⌜ (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt) ∧ writepmap p = m ⌝ by
      tclear * -
      tmonotone
      unveil_temporal
      all_goals grind
    tapply Lentil.leads_to_conseq_lhs cov
    tapply Lentil.leads_to_exists_lhs'
    tintro m
    thave hL := hLoop m
    thave imp : ⌜ pc p = InitiatorWaitForQuiescence ∧ writepmap p = m ⌝ ⇒ ⌜ pc p = InitiatorWaitForQuiescence ⌝ by
      tclear * -
      tmonotone
      unveil_temporal
      all_goals grind
    thave sp : ⌜ pc p = InitiatorWaitForQuiescence ∧ writepmap p = m ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
      tapply Lentil.leads_to_conseq_lhs imp hIW
    tapply Lentil.leads_to_trans hL sp
  thave hLK : ⌜ pc p = InitiatorLockPmap ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    thave cov : ⌜ pc p = InitiatorLockPmap ⌝ ⇒ ∃ m : pmap, ⌜ pc p = InitiatorLockPmap ∧ writepmap p = m ⌝ by
      tclear * -
      tmonotone
      unveil_temporal
      all_goals grind
    tapply Lentil.leads_to_conseq_lhs cov
    tapply Lentil.leads_to_exists_lhs'
    tintro m
    thave_veil_temporal_lemma s := lockPmapStage p m ⟨hNext, sfL, hRel⟩
    thave imp : ⌜ pc p = InitiatorForSend ⌝ ⇒ ⌜ (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt) ⌝ by
      tclear * -
      tmonotone
      unveil_temporal
      all_goals grind
    thave sp : ⌜ pc p = InitiatorForSend ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
      tapply Lentil.leads_to_conseq_lhs imp hLP
    tapply Lentil.leads_to_trans s sp
  thave hID : ⌜ pc p = InitiatorDeactivate ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    thave_veil_temporal_lemma s := oID p ⟨hNext, hW⟩
    tapply Lentil.leads_to_trans s hLK
  thave hMCh : ⌜ pc p = MainChoose ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    thave_veil_temporal_lemma s := oMC p ⟨hNext, hW⟩
    thave imp : ⌜ pc p = InitiatorDeactivate ∨ pc p = MainHandleInterrupt ⌝ ⇒ (⌜ pc p = InitiatorDeactivate ⌝ ∨ ⌜ pc p = MainHandleInterrupt ⌝) by
      tclear * -
      tmonotone
      unveil_temporal
      all_goals grind
    thave sp : ⌜ pc p = InitiatorDeactivate ∨ pc p = MainHandleInterrupt ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
      tapply Lentil.leads_to_conseq_lhs imp
      tapply Lentil.leads_to_or_lhs'
      tsplit_ands
      · tassumption
      · tassumption
    tapply Lentil.leads_to_trans s sp
  thave all : ∀ c : pcLabel, ⌜ pc p = c ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    tintro c
    by_cases hl : (c = InitiatorForSend ∨ c = InitiatorCheckCpuPmap ∨ c = InitiatorLockAction ∨ c = InitiatorSetActionNeeded ∨ c = InitiatorUnlockAction ∨ c = InitiatorInterrupt)
    · thave imp : ⌜ pc p = c ⌝ ⇒ ⌜ (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt) ⌝ by
        tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      tapply Lentil.leads_to_conseq_lhs imp hLP
    · rcases pcLabel_EnumClass.complete c with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        subst h
      all_goals first | tassumption | (exfalso; simp at hl)
  thave cov : ⌜ True ⌝ ⇒ ∃ c : pcLabel, ⌜ pc p = c ⌝ by
    tclear * -
    tmonotone
    unveil_temporal
    all_goals first | exact ⟨_, rfl⟩ | grind
  thave fin : ⌜ True ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    tapply Lentil.leads_to_conseq_lhs cov
    tapply Lentil.leads_to_exists_lhs' all
  tclear * - fin
  ttoggle_goal_under_always
  treplace fin := Lentil.always_weaken fin
  tapply fin
  tclear fin
  unveil_temporal
  all_goals trivial
end

-- lemma module TlbIwqCell
section
set_option maxHeartbeats 10000000 in
veil_temporal_lemma iwqCell (q : processor) (m : pmap) (f : processor → Bool) (c : processor) :
    (□ ⟨NextStep⟩ ∧ (∀ p : processor, 𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p
        ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p
        ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p
        ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p
        ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p
        ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p
        ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p
        ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p
        ∨ ReactivateResponder p)) ∧
      □ ⌜ active_iff ⌝ ∧ □ ⌜ plock_held ⌝ ∧ □ ⌜ todo_booted ⌝ ∧ □ ⌜ todo_other ⌝ ∧ □ ⌜ sent_needed ⌝ ∧ □ ⌜ sent_noresp ⌝ ∧ □ ⌜ sent_pending ⌝) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ⌝ ↝
     ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝) := by
  tstart hNext hAll hAI hPH hTB hTO hSN hSR hSP
  thave hq := hAll q
  thave hc := hAll c
  thave_veil_temporal_lemma h0 := iwqA0 q m f c ⟨hNext, hq, hAI, hPH, hTB⟩
  thave_veil_temporal_lemma h1 := iwqA1 q m f c ⟨hNext, hc, h0⟩
  thave_veil_temporal_lemma h2 := iwqA2 q m f c ⟨hNext, hc, hSN, h1⟩
  thave_veil_temporal_lemma h3 := iwqA3 q m f c ⟨hNext, hc, hSP, h2⟩
  thave_veil_temporal_lemma h4 := iwqA4 q m f c ⟨hNext, hq, hAI, h3⟩
  thave_veil_temporal_lemma h5 := iwqA5 q m f c ⟨hNext, hc, h4⟩
  thave_veil_temporal_lemma h6 := iwqA6 q m f c ⟨hNext, hc, h5, h3⟩
  thave_veil_temporal_lemma h7 := iwqA7 q m f c ⟨hNext, hc, h6⟩
  thave hCover : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ⌝ ⇒
      (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ (userpmap c ≠ m ∨ pc c = ResponderLockAction) ⌝ ∨
       ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderDeactivate ⌝ ∨
       ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderCheck ⌝ ∨
       ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ (pc c = MainHandleInterrupt ∨ pc c = ResponderReactivate) ⌝ ∨
       ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ (pc c = InitiatorLockPmap ∨ pc c = InitiatorForSend ∨ pc c = InitiatorCheckCpuPmap ∨ pc c = InitiatorLockAction ∨ pc c = InitiatorSetActionNeeded ∨ pc c = InitiatorUnlockAction ∨ pc c = InitiatorInterrupt ∨ pc c = InitiatorWaitForQuiescence ∨ pc c = InitiatorUpdateEntry ∨ pc c = InitiatorMaybeRefreshOwnTlb ∨ pc c = InitiatorUnlockPmap ∨ pc c = InitiatorReactivate) ⌝ ∨
       ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = InitiatorDeactivate ⌝ ∨
       ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = MainChoose ⌝ ∨
       ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ∧ userpmap c = m ∧ pc c = MainCheck ⌝) by
    tclear * - hTB hTO hSR
    tmonotone
    unveil_temporal
    have ht1 := hTB q c
    have ht2 := hTO q c
    have hpc := pcLabel_EnumClass.complete (s.pc c)
    by_cases hu : s.userpmap c = m
    · have h3 := hSR c q (by grind)
      clear hTB hTO hSR
      rcases hpc with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
      all_goals grind
    · clear hTB hTO hSR hpc
      grind
  tapply Lentil.leads_to_conseq_lhs hCover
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
  tapply Lentil.leads_to_or_lhs'
  tsplit_ands
  · tassumption
  tapply Lentil.leads_to_or_lhs'
  tsplit_ands
  · tassumption
  tapply Lentil.leads_to_or_lhs'
  tsplit_ands
  · tassumption
  tassumption
end

-- lemma module TlbIwqRow
section
set_option maxHeartbeats 10000000 in
veil_temporal_lemma iwqRow (q : processor) (m : pmap) (f : processor → Bool) :
    (□ ⟨NextStep⟩ ∧ (∀ p : processor, 𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p
        ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p
        ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p
        ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p
        ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p
        ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p
        ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p
        ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p
        ∨ ReactivateResponder p)) ∧
      □ ⌜ active_iff ⌝ ∧ □ ⌜ plock_held ⌝ ∧ □ ⌜ todo_booted ⌝ ∧ □ ⌜ todo_other ⌝ ∧ □ ⌜ sent_needed ⌝ ∧ □ ⌜ sent_noresp ⌝ ∧ □ ⌜ sent_pending ⌝) |-tl-
    (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ⌝ ↝
     (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨
      ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝)) := by
  tstart hNext hAll hAI hPH hTB hTO hSN hSR hSP
  by_cases hf : ∃ c, f c = true
  · obtain ⟨c, hfc⟩ := hf
    thave_veil_temporal_lemma hC := iwqCell q m f c ⟨hNext, hAll, hAI, hPH, hTB, hTO, hSN, hSR, hSP⟩
    thave hl : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ⌝ ⇒
        ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ∧ todo q c ⌝ by
      tclear * -
      tmonotone
      unveil_temporal
      all_goals grind
    thave hr : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝ ⇒
        (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨
         ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝) by
      tclear * -
      tmonotone
      unveil_temporal
      all_goals grind
    tapply Lentil.leads_to_conseq hl hr hC
  · thave hq := hAll q
    tclear hAll hAI hPH hTB hTO hSN hSR hSP
    trevert hNext hq
    tapply Lentil.wf1_original'
    tsplit_ands
    · tmonotone
      unveil_temporal
      rcases h_1 with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1
      all_goals grind
    · tmonotone
      unveil_temporal
      all_goals grind
    · tmonotone
      unveil_temporal
      all_goals grind
end

-- lemma module TlbPfIwq
section
prove_veil_temporal_lemma iwqProgress := by
  tstart hNext hAll hAI hPH hTB hTO hSN hSR hSP hFin
  thave hLat : ∀ k : Nat, ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ rowCount (todo q) = k ⌝ ↝ ⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ by
    tapply Lentil.leads_to_lattice (show WellFounded (· < ·) from Nat.lt_wfRel.wf)
    tintro k
    thave hCov : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ rowCount (todo q) = k ⌝ ⇒
        ∃ f : processor → Bool, ⌞ rowCount f = k ∧ {y | f y = true}.Finite ⌟ ∧ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = f y) ⌝ by
      tclear * - hTB hFin
      tmonotone
      unveil_temporal
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨s.todo q, ⟨h3, hFin.subset (fun y hy => hTB q y hy)⟩, h1, h2, fun y => rfl⟩
    tapply Lentil.leads_to_conseq_lhs hCov
    tapply Lentil.leads_to_exists_lhs'
    tintro f
    trewrite [← Lentil.leads_to_pure_and_lhs]
    tintro hφ
    obtain ⟨hk, hfin⟩ := hφ
    thave_veil_temporal_lemma hR := iwqRow q m f ⟨hNext, hAll, hAI, hPH, hTB, hTO, hSN, hSR, hSP⟩
    thave hr : (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨
         ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ y, todo q y = true → f y = true) ∧ ∃ w, f w = true ∧ todo q w = false ⌝) ⇒
        (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨ ∃ d, ⌞ d < k ⌟ ∧ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ rowCount (todo q) = d ⌝) by
      tclear * -
      tmonotone
      unveil_temporal
      rcases h with hG | ⟨h1, h2, h3, w, hw1, hw2⟩
      · exact Or.inl hG
      · have hlt := rowCount_clear_lt f (s.todo q) w hfin hw1 h3 hw2
        exact Or.inr ⟨rowCount (s.todo q), by omega, h1, h2, rfl⟩
    tapply Lentil.leads_to_conseq_rhs hr hR
  thave hCov2 : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ⇒ ∃ k : Nat, ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ rowCount (todo q) = k ⌝ by
    tclear * -
    tmonotone
    unveil_temporal
    exact ⟨_, h.1, h.2, rfl⟩
  tapply Lentil.leads_to_conseq_lhs hCov2
  tapply Lentil.leads_to_exists_lhs' hLat
end

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem initializer_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
        pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
        pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
      (fun _ _ => True)
      (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
        pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named

@[veil]
theorem BootProcessor_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor) (m : pmap),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@BootProcessor.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p m)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem HandleInterrupt_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@HandleInterrupt.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited
          pageEntry pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem CheckActionNeeded_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CheckActionNeeded.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited
          pageEntry pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem SkipInitiator_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@SkipInitiator.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem BeginShootdown_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor) (m : pmap),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@BeginShootdown.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited
          pageEntry pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p m)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem MainCheckTlb_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@MainCheckTlb.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem ChooseInitiator_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ChooseInitiator.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited
          pageEntry pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem AcquirePmapLock_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@AcquirePmapLock.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited
          pageEntry pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem ExitShootdownCpuLoop_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ]
    [ExitShootdownCpuLoop_dec_0 :
      veil_delta% @ivyTLB.ExitShootdownCpuLoop._veil_dec_type_0 processor χ pmap pageEntry pcLabel χ_rep] :
    ∀ (p : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ExitShootdownCpuLoop.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited
          pageEntry pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub ExitShootdownCpuLoop_dec_0 p)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem SelectShootdownCpu_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor) (cpu : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@SelectShootdownCpu.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited
          pageEntry pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p cpu)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem CheckCpuPmap_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CheckCpuPmap.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem AcquireActionLockForCpu_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@AcquireActionLockForCpu.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited
          pageEntry pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem SetActionNeeded_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@SetActionNeeded.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited
          pageEntry pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem UnlockActionForCpu_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UnlockActionForCpu.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited
          pageEntry pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem InterruptCpu_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@InterruptCpu.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem ExitQuiescenceLoop_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ]
    [ExitShootdownCpuLoop_dec_0 :
      veil_delta% @ivyTLB.ExitShootdownCpuLoop._veil_dec_type_0 processor χ pmap pageEntry pcLabel χ_rep] :
    ∀ (p : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ExitQuiescenceLoop.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited
          pageEntry pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub ExitShootdownCpuLoop_dec_0 p)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem UpdatePageEntry_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor) (e : pageEntry),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UpdatePageEntry.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited
          pageEntry pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p e)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem MaybeRefreshOwnTlb_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@MaybeRefreshOwnTlb.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited
          pageEntry pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem UnlockPmap_booted_finite (ρ : Type) (σ : Type) (processor : Type) [processor_dec_eq : DecidableEq.{1} processor]
    [processor_inhabited : Inhabited.{1} processor] (pmap : Type) [pmap_dec_eq : DecidableEq.{1} pmap]
    [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type) [pageEntry_dec_eq : DecidableEq.{1} pageEntry]
    [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type) [pcLabel_dec_eq : DecidableEq.{1} pcLabel]
    [pcLabel_inhabited : Inhabited.{1} pcLabel] [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UnlockPmap.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem ReactivateInitiator_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReactivateInitiator.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited
          pageEntry pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem RefreshTlbFromPmap_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@RefreshTlbFromPmap.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited
          pageEntry pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem DeactivateResponder_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@DeactivateResponder.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited
          pageEntry pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem AcquireResponderActionLock_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@AcquireResponderActionLock.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq
          pmap_inhabited pageEntry pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited
          pcLabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub p)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem ClearActionNeeded_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClearActionNeeded.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited
          pageEntry pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem UnlockResponderAction_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@UnlockResponderAction.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited
          pageEntry pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite

@[veil]
theorem ReactivateResponder_booted_finite (ρ : Type) (σ : Type) (processor : Type)
    [processor_dec_eq : DecidableEq.{1} processor] [processor_inhabited : Inhabited.{1} processor] (pmap : Type)
    [pmap_dec_eq : DecidableEq.{1} pmap] [pmap_inhabited : Inhabited.{1} pmap] (pageEntry : Type)
    [pageEntry_dec_eq : DecidableEq.{1} pageEntry] [pageEntry_inhabited : Inhabited.{1} pageEntry] (pcLabel : Type)
    [pcLabel_dec_eq : DecidableEq.{1} pcLabel] [pcLabel_inhabited : Inhabited.{1} pcLabel]
    [pcLabel_Enum : @pcLabel_EnumClass pcLabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain processor pmap pageEntry pcLabel __veil_f)
          (State.Label.toCodomain processor pmap pageEntry pcLabel __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory processor pmap pageEntry pcLabel) ρ] :
    ∀ (p : processor),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReactivateResponder.ext ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited
          pageEntry pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub p)
        (@Assumptions ρ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum ρ_sub)
        (@Invariants ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@booted_finite ρ σ processor processor_dec_eq processor_inhabited pmap pmap_dec_eq pmap_inhabited pageEntry
          pageEntry_dec_eq pageEntry_inhabited pcLabel pcLabel_dec_eq pcLabel_inhabited pcLabel_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [booted_finite]
  repeat' (first | intro _ | split)
  all_goals first | exact finite_point_update _ _ _ _ _ h_booted_finite | exact h_booted_finite
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/ivy-tlb/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end ivyTLB
