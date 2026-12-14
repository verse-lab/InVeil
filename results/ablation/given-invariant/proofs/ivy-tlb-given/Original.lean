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

-- lemma module TemporalGlue
section
/-- An always-implication gives a leads-to. -/
theorem tg_imp {σ : Type} {P Q : Lentil.pred σ} :
    (P ⇒ Q) |-tl- (P ↝ Q) := by
  tstart h
  tunfold Lentil.leads_to Lentil.always_implies at *
  tmonotone
  tintro hp
  tapply Lentil.now_weaken_to_eventually
  tapply h hp

/-- Two leads-tos with one target give one from the disjunction. -/
theorem tg_or_lhs {σ : Type} {Q1 Q2 R : Lentil.pred σ} :
    ((Q1 ↝ R) ∧ (Q2 ↝ R)) |-tl- ((Q1 ∨ Q2) ↝ R) := by
  tstart h1 h2
  trewrite [← Lentil.leads_to_or_lhs]
  tsplit_ands
  · tassumption
  · tassumption

/-- Plain chaining. -/
theorem tg_trans {σ : Type} {P Q R : Lentil.pred σ} :
    ((P ↝ Q) ∧ (Q ↝ R)) |-tl- (P ↝ R) := by
  tstart h1 h2
  tapply Lentil.leads_to_trans h1 h2

/-- Leads-to chaining through a two-way split. -/
theorem tg_or2 {σ : Type} {P Q1 Q2 R : Lentil.pred σ} :
    ((P ↝ (Q1 ∨ Q2)) ∧ (Q1 ↝ R) ∧ (Q2 ↝ R)) |-tl- (P ↝ R) := by
  tstart h1 h2 h3
  thave h4 : (Q1 ∨ Q2) ↝ R by
    trewrite [← Lentil.leads_to_or_lhs]
    tsplit_ands
    · tassumption
    · tassumption
  tapply Lentil.leads_to_trans h1 h4

/-- A stage that reaches the next stage or the target directly. -/
theorem tg_or2r {σ : Type} {P Q R : Lentil.pred σ} :
    ((P ↝ (Q ∨ R)) ∧ (Q ↝ R)) |-tl- (P ↝ R) := by
  tstart h1 h2
  thave h3 : R ↝ R by
    tapply Lentil.leads_to_refl
  thave h4 : (Q ∨ R) ↝ R by
    trewrite [← Lentil.leads_to_or_lhs]
    tsplit_ands
    · tassumption
    · tassumption
  tapply Lentil.leads_to_trans h1 h4

/-- A stage that reaches one of two next stages or the target directly. -/
theorem tg_or3r {σ : Type} {P Q1 Q2 R : Lentil.pred σ} :
    ((P ↝ (Q1 ∨ Q2 ∨ R)) ∧ (Q1 ↝ R) ∧ (Q2 ↝ R)) |-tl- (P ↝ R) := by
  tstart h1 h2 h3
  thave h0 : R ↝ R by
    tapply Lentil.leads_to_refl
  thave h4 : (Q2 ∨ R) ↝ R by
    trewrite [← Lentil.leads_to_or_lhs]
    tsplit_ands
    · tassumption
    · tassumption
  thave h5 : (Q1 ∨ Q2 ∨ R) ↝ R by
    trewrite [← Lentil.leads_to_or_lhs]
    tsplit_ands
    · tassumption
    · tassumption
  tapply Lentil.leads_to_trans h1 h5

/-- Eliminate a parameter fixed in front of a leads-to. -/
theorem tg_elim {σ : Type} {α : Sort u} {F : α → Lentil.pred σ} {P G : Lentil.pred σ} :
    ((∀ x, F x ↝ G) ∧ (P ⇒ ∃ x, F x)) |-tl- (P ↝ G) := by
  tstart hLat hCover
  tunfold Lentil.leads_to Lentil.always_implies at *
  trewrite [← Lentil.always_forall] at hLat
  tmonotone
  tintro hp
  tspecialize hCover hp
  trcases hCover with ⟨m, hm⟩
  tspecialize hLat m
  tapply hLat
  tassumption

/-- A leads-to from each witness gives one from the existential. -/
theorem tg_exists_lhs {σ : Type} {α : Sort u} {F : α → Lentil.pred σ} {G : Lentil.pred σ} :
    (∀ x, F x ↝ G) |-tl- ((∃ x, F x) ↝ G) := by
  tstart hLat
  tunfold Lentil.leads_to at *
  trewrite [← Lentil.always_forall] at hLat
  tmonotone
  tintro hp
  trcases hp with ⟨m, hm⟩
  tspecialize hLat m
  tapply hLat
  tassumption

/-- Leads-to under a bounded existential. -/
theorem tg_exists {σ : Type} {α : Sort u} {P : α → Prop} {A B : α → Lentil.pred σ} :
    (∀ x, A x ↝ B x) |-tl- ((∃ x, ⌞ P x ⌟ ∧ A x) ↝ (∃ x, ⌞ P x ⌟ ∧ B x)) := by
  tstart h
  tunfold Lentil.leads_to at *
  trewrite [← Lentil.always_forall] at h
  tmonotone
  tintro hex
  trcases hex with ⟨x, hPx, hAx⟩
  tpull_pure hPx
  tspecialize h x hAx
  tclear hAx
  tadvance h
  tapply Lentil.now_weaken_to_eventually
  texists x
  tsplit_ands
  · tprove_pure
    exact hPx
  · tassumption

/-- A condition that always leads to `Q`, or else gives `Q` at once, gives `Q` infinitely often. -/
theorem tg_inf {σ : Type} {P Q : Lentil.pred σ} :
    ((P ↝ Q) ∧ ((¬ P) ⇒ Q)) |-tl- (□ ◇ Q) := by
  tstart h1 h2
  tunfold Lentil.leads_to Lentil.always_implies at *
  tmonotone
  tby_cases hp : P
  · tapply h1 hp
  · tapply Lentil.now_weaken_to_eventually
    tapply h2 hp

/-- A condition that always holds and leads to `Q` gives `Q` infinitely often. -/
theorem tg_inf2 {σ : Type} {P Q : Lentil.pred σ} :
    ((P ↝ Q) ∧ □ P) |-tl- (□ ◇ Q) := by
  tstart h1 h2
  tunfold Lentil.leads_to at *
  tmonotone
  tapply h1 h2
end

-- lemma module ListWitness
section
/-- Removing a pending element shrinks a covering list. -/
theorem tg_erase {α : Type} [DecidableEq α] (R : List α) (cpu : α) (t t' : α → Bool)
    (hR : ∀ c, t c = true → c ∈ R) (hcpu : t cpu = true)
    (ht : ∀ c, t' c = true → t c = true ∧ c ≠ cpu) :
    (R.erase cpu).length < R.length ∧ ∀ c, t' c = true → c ∈ R.erase cpu := by
  have hmem : cpu ∈ R := hR cpu hcpu
  constructor
  · rw [List.length_erase_of_mem hmem]
    have : 0 < R.length := List.length_pos_of_mem hmem
    omega
  · intro c hc
    obtain ⟨h1, h2⟩ := ht c hc
    exact (List.mem_erase_of_ne h2).mpr (hR c h1)

/-- The same, as the existential a stage needs. -/
theorem tg_erase_ex {α : Type} [DecidableEq α] (R : List α) (cpu : α) (t t' : α → Bool)
    (hR : ∀ c, t c = true → c ∈ R) (hcpu : t cpu = true)
    (ht : ∀ c, t' c = true → t c = true ∧ c ≠ cpu) :
    ∃ R' : List α, R'.length < R.length ∧ ∀ c, t' c = true → c ∈ R' :=
  ⟨R.erase cpu, tg_erase R cpu t t' hR hcpu ht⟩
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

-- The model's safety clause NoError (`error = false`) restates the given TlbNoError (`¬ error`):
-- a single-state derivation, so its goals follow from TlbNoError's goals.
derive [NoError] from [TlbNoError]
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/ablation/given-invariant/proofs/ivy-tlb-given/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end ivyTLB
