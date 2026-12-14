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

set_option maxHeartbeats 20000000000 in
set_option veil.smt.trust false in
prove_temporal_by [NonStarvation]
  set_option maxHeartbeats 20000000000 in
  set_option veil.temporal.moduleAtoms true in
    temporal_named_invariants [TlbPLInv, TlbPLUniq, TlbMatchInv, TlbALInv, TlbActiveInv, TlbTodoInv, TlbPh2Inv_proc_needed, TlbPh2Inv_proc_pc, TlbPh2Inv_proc_waiting]
    tintro hFair p0
    thave hFin : □ ⌜ ∃ L : List processor, ∀ c, pc c ≠ Boot → c ∈ L ⌝ by
      tclear * - hInit hNext
      trewrite [Lentil.always_induction]
      tsplit_ands
      · tclear hNext
        unveil_temporal
        exact ⟨[], by grind⟩
      · tclear hInit
        tmonotone
        unveil_temporal
        obtain ⟨L, hL⟩ := h
        rcases hNext with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩
        all_goals exact ⟨x :: L, by grind⟩
    thave hHold : ∀ (q : processor) (m : pmap), ⌜ (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt ∨ pc q = InitiatorWaitForQuiescence ∨ pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb ∨ pc q = InitiatorUnlockPmap) ∧ writepmap q = m ⌝ ↝ ⌜ pc q = InitiatorReactivate ∧ ¬ plock m ⌝ by
      tintro q m
      thave hH1 : ⌜ pc q = InitiatorUnlockPmap ∧ writepmap q = m ⌝ ↝ ⌜ pc q = InitiatorReactivate ∧ ¬ plock m ⌝ by
        tobtain ⟨hWFo, -, -, -⟩ := hFair q
        tclear * - hNext hWFo
        trevert hNext hWFo
        trewrite [← Lentil.and_imp]
        tapply Lentil.wf1_original
        tsplit_ands
        · skip
          tmonotone
          unveil_temporal
          rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
          all_goals grind (splits := 30)
        · skip
          tmonotone
          unveil_temporal
          all_goals grind (splits := 30)
        · skip
          tmonotone
          unveil_temporal
          grind
      thave hH2 : ⌜ pc q = InitiatorMaybeRefreshOwnTlb ∧ writepmap q = m ⌝ ↝ ⌜ pc q = InitiatorUnlockPmap ∧ writepmap q = m ⌝ by
        tobtain ⟨hWFo, -, -, -⟩ := hFair q
        tclear * - hNext hWFo
        trevert hNext hWFo
        trewrite [← Lentil.and_imp]
        tapply Lentil.wf1_original
        tsplit_ands
        · skip
          tmonotone
          unveil_temporal
          rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
          all_goals grind (splits := 30)
        · skip
          tmonotone
          unveil_temporal
          all_goals grind (splits := 30)
        · skip
          tmonotone
          unveil_temporal
          grind
      thave hH3 : ⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ↝ ⌜ pc q = InitiatorMaybeRefreshOwnTlb ∧ writepmap q = m ⌝ by
        tobtain ⟨hWFo, -, -, -⟩ := hFair q
        tclear * - hNext hWFo
        trevert hNext hWFo
        trewrite [← Lentil.and_imp]
        tapply Lentil.wf1_original
        tsplit_ands
        · skip
          tmonotone
          unveil_temporal
          rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
          all_goals grind (splits := 30)
        · skip
          tmonotone
          unveil_temporal
          all_goals grind (splits := 30)
        · skip
          tmonotone
          unveil_temporal
          simp -failIfUnchanged only [exists_const] at *
          grind
      thave hH4 : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ↝ ⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ by
        thave hW0 : ∀ (R : List processor), ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ ∀ x, ¬ todo q x ⌝ ↝ (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨ ∃ R' : List processor, ⌞ R'.length < R.length ⌟ ∧ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R') ⌝) by
          tintro R
          tobtain ⟨hWFo, -, -, -⟩ := hFair q
          tclear * - hNext hWFo
          trevert hNext hWFo
          trewrite [← Lentil.and_imp]
          tapply Lentil.wf1_original
          tsplit_ands
          · skip
            tmonotone
            unveil_temporal
            rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
            on_goal 15 =>
              obtain ⟨x, cpu, hx⟩ := h2
              by_cases hxq : x = q
              · subst x
                have hw := tg_erase_ex R cpu (s.todo q) (s'.todo q) (by grind) (by grind) (by grind)
                grind
              · grind (splits := 30)
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            grind
        thave hWa : ∀ (R : List processor) (c : processor), ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c ≠ m ⌝ ↝ (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨ ∃ R' : List processor, ⌞ R'.length < R.length ⌟ ∧ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R') ⌝) by
          tintro R c
          thave hP1 : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c ≠ m ⌝ ⇒ ⌜ pc c ≠ Boot ⌝ by
            tclear * - h_TlbTodoInv
            tmonotone
            unveil_temporal
            have := h_TlbTodoInv q c
            grind
          tobtain ⟨hWFo, -, -, -⟩ := hFair q
          tclear * - hNext hWFo hP1
          trevert hNext hWFo
          trewrite [← Lentil.and_imp]
          tapply Lentil.wf1_original
          tsplit_ands
          · skip
            tmonotone
            unveil_temporal
            rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
            on_goal 15 =>
              obtain ⟨x, cpu, hx⟩ := h2
              by_cases hxq : x = q
              · subst x
                have hw := tg_erase_ex R cpu (s.todo q) (s'.todo q) (by grind) (by grind) (by grind)
                grind
              · grind (splits := 30)
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            on_goal 15 =>
              have hw := tg_erase_ex R w (s.todo q) (s'.todo q) (by grind) (by grind) (by grind)
              grind
            all_goals grind (splits := 30)
          · tclear hP1
            tmonotone
            unveil_temporal
            grind
        thave hS0 : ∀ (R : List processor) (c : processor), ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderLockAction ⌝ ↝ (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨ ∃ R' : List processor, ⌞ R'.length < R.length ⌟ ∧ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R') ⌝) by
          tintro R c
          thave hP1 : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderLockAction ⌝ ⇒ ⌜ plock m ⌝ by
            tclear * - h_TlbPLInv
            tmonotone
            unveil_temporal
            have := h_TlbPLInv m
            grind
          thave hP3 : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderLockAction ⌝ ⇒ ⌜ ¬ active c ⌝ by
            tclear * - h_TlbActiveInv
            tmonotone
            unveil_temporal
            have := h_TlbActiveInv c
            grind
          tobtain ⟨hWFo, -, -, -⟩ := hFair q
          tclear * - hNext hWFo hP1 hP3
          trevert hNext hWFo
          trewrite [← Lentil.and_imp]
          tapply Lentil.wf1_original
          tsplit_ands
          · tclear hP3
            tmonotone
            unveil_temporal
            rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
            on_goal 15 =>
              obtain ⟨x, cpu, hx⟩ := h2
              by_cases hxq : x = q
              · subst x
                have hw := tg_erase_ex R cpu (s.todo q) (s'.todo q) (by grind) (by grind) (by grind)
                grind
              · grind (splits := 30)
            all_goals grind (splits := 30)
          · tclear hP3
            tmonotone
            unveil_temporal
            on_goal 15 =>
              have hw := tg_erase_ex R w (s.todo q) (s'.todo q) (by grind) (by grind) (by grind)
              grind
            all_goals grind (splits := 30)
          · tclear hP1
            tmonotone
            unveil_temporal
            grind
        thave hS1 : ∀ (R : List processor) (c : processor), ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderDeactivate ⌝ ↝ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderLockAction ⌝ ∨ (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨ ∃ R' : List processor, ⌞ R'.length < R.length ⌟ ∧ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R') ⌝)) by
          tintro R c
          tobtain ⟨hWFo, -, -, -⟩ := hFair c
          tclear * - hNext hWFo
          trevert hNext hWFo
          trewrite [← Lentil.and_imp]
          tapply Lentil.wf1_original
          tsplit_ands
          · skip
            tmonotone
            unveil_temporal
            rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
            on_goal 15 =>
              obtain ⟨x, cpu, hx⟩ := h2
              by_cases hxq : x = q
              · subst x
                have hw := tg_erase_ex R cpu (s.todo q) (s'.todo q) (by grind) (by grind) (by grind)
                grind
              · grind (splits := 30)
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            grind
        thave hS2 : ∀ (R : List processor) (c : processor), ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderCheck ⌝ ↝ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderDeactivate ⌝ ∨ (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨ ∃ R' : List processor, ⌞ R'.length < R.length ⌟ ∧ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R') ⌝)) by
          tintro R c
          thave hP1 : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderCheck ⌝ ⇒ ⌜ actionneeded c ⌝ by
            tclear * - h_TlbPh2Inv_proc_needed
            tmonotone
            unveil_temporal
            obtain ⟨hq1, hq2, hq3, hq4, hq5, hq6⟩ := h
            have hcq : c ≠ q := by rintro rfl; grind
            exact h_TlbPh2Inv_proc_needed q c hq1 hcq (by grind) (by grind)
          tobtain ⟨hWFo, -, -, -⟩ := hFair c
          tclear * - hNext hWFo hP1
          trevert hNext hWFo
          trewrite [← Lentil.and_imp]
          tapply Lentil.wf1_original
          tsplit_ands
          · skip
            tmonotone
            unveil_temporal
            rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
            on_goal 15 =>
              obtain ⟨x, cpu, hx⟩ := h2
              by_cases hxq : x = q
              · subst x
                have hw := tg_erase_ex R cpu (s.todo q) (s'.todo q) (by grind) (by grind) (by grind)
                grind
              · grind (splits := 30)
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            all_goals grind (splits := 30)
          · tclear hP1
            tmonotone
            unveil_temporal
            grind
        thave hS3a : ∀ (R : List processor) (c : processor), ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = MainHandleInterrupt ⌝ ↝ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderCheck ⌝ ∨ (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨ ∃ R' : List processor, ⌞ R'.length < R.length ⌟ ∧ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R') ⌝)) by
          tintro R c
          thave hP1 : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = MainHandleInterrupt ⌝ ⇒ ⌜ interrupt c ⌝ by
            tclear * - h_TlbPh2Inv_proc_waiting
            tmonotone
            unveil_temporal
            obtain ⟨hq1, hq2, hq3, hq4, hq5, hq6⟩ := h
            have hcq : c ≠ q := by rintro rfl; grind
            have hwait := h_TlbPh2Inv_proc_waiting q c hq1 hcq (by grind) (by grind)
            grind
          tobtain ⟨hWFo, -, -, -⟩ := hFair c
          tclear * - hNext hWFo hP1
          trevert hNext hWFo
          trewrite [← Lentil.and_imp]
          tapply Lentil.wf1_original
          tsplit_ands
          · skip
            tmonotone
            unveil_temporal
            rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
            on_goal 15 =>
              obtain ⟨x, cpu, hx⟩ := h2
              by_cases hxq : x = q
              · subst x
                have hw := tg_erase_ex R cpu (s.todo q) (s'.todo q) (by grind) (by grind) (by grind)
                grind
              · grind (splits := 30)
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            all_goals grind (splits := 30)
          · tclear hP1
            tmonotone
            unveil_temporal
            grind
        thave hS3b : ∀ (R : List processor) (c : processor), ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderReactivate ⌝ ↝ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderCheck ⌝ ∨ (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨ ∃ R' : List processor, ⌞ R'.length < R.length ⌟ ∧ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R') ⌝)) by
          tintro R c
          tobtain ⟨hWFo, -, -, -⟩ := hFair c
          tclear * - hNext hWFo
          trevert hNext hWFo
          trewrite [← Lentil.and_imp]
          tapply Lentil.wf1_original
          tsplit_ands
          · skip
            tmonotone
            unveil_temporal
            rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
            on_goal 15 =>
              obtain ⟨x, cpu, hx⟩ := h2
              by_cases hxq : x = q
              · subst x
                have hw := tg_erase_ex R cpu (s.todo q) (s'.todo q) (by grind) (by grind) (by grind)
                grind
              · grind (splits := 30)
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            grind
        thave hS4 : ∀ (R : List processor) (c : processor), ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ (pc c = InitiatorLockPmap ∨ pc c = InitiatorForSend ∨ pc c = InitiatorCheckCpuPmap ∨ pc c = InitiatorLockAction ∨ pc c = InitiatorSetActionNeeded ∨ pc c = InitiatorUnlockAction ∨ pc c = InitiatorInterrupt ∨ pc c = InitiatorWaitForQuiescence ∨ pc c = InitiatorUpdateEntry ∨ pc c = InitiatorMaybeRefreshOwnTlb ∨ pc c = InitiatorUnlockPmap ∨ pc c = InitiatorReactivate) ⌝ ↝ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = MainHandleInterrupt ⌝ ∨ (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨ ∃ R' : List processor, ⌞ R'.length < R.length ⌟ ∧ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R') ⌝)) by
          tintro R c
          thave hP3 : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ (pc c = InitiatorLockPmap ∨ pc c = InitiatorForSend ∨ pc c = InitiatorCheckCpuPmap ∨ pc c = InitiatorLockAction ∨ pc c = InitiatorSetActionNeeded ∨ pc c = InitiatorUnlockAction ∨ pc c = InitiatorInterrupt ∨ pc c = InitiatorWaitForQuiescence ∨ pc c = InitiatorUpdateEntry ∨ pc c = InitiatorMaybeRefreshOwnTlb ∨ pc c = InitiatorUnlockPmap ∨ pc c = InitiatorReactivate) ⌝ ⇒ ⌜ ¬ active c ⌝ by
            tclear * - h_TlbActiveInv
            tmonotone
            unveil_temporal
            have := h_TlbActiveInv c
            grind
          tobtain ⟨hWFo, -, -, -⟩ := hFair q
          tclear * - hNext hWFo hP3
          trevert hNext hWFo
          trewrite [← Lentil.and_imp]
          tapply Lentil.wf1_original
          tsplit_ands
          · tclear hP3
            tmonotone
            unveil_temporal
            rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
            on_goal 15 =>
              obtain ⟨x, cpu, hx⟩ := h2
              by_cases hxq : x = q
              · subst x
                have hw := tg_erase_ex R cpu (s.todo q) (s'.todo q) (by grind) (by grind) (by grind)
                grind
              · grind (splits := 30)
            all_goals grind (splits := 30)
          · tclear hP3
            tmonotone
            unveil_temporal
            on_goal 15 =>
              have hw := tg_erase_ex R w (s.todo q) (s'.todo q) (by grind) (by grind) (by grind)
              grind
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            grind
        thave hS5 : ∀ (R : List processor) (c : processor), ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = InitiatorDeactivate ⌝ ↝ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ (pc c = InitiatorLockPmap ∨ pc c = InitiatorForSend ∨ pc c = InitiatorCheckCpuPmap ∨ pc c = InitiatorLockAction ∨ pc c = InitiatorSetActionNeeded ∨ pc c = InitiatorUnlockAction ∨ pc c = InitiatorInterrupt ∨ pc c = InitiatorWaitForQuiescence ∨ pc c = InitiatorUpdateEntry ∨ pc c = InitiatorMaybeRefreshOwnTlb ∨ pc c = InitiatorUnlockPmap ∨ pc c = InitiatorReactivate) ⌝ ∨ (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨ ∃ R' : List processor, ⌞ R'.length < R.length ⌟ ∧ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R') ⌝)) by
          tintro R c
          tobtain ⟨hWFo, -, -, -⟩ := hFair c
          tclear * - hNext hWFo
          trevert hNext hWFo
          trewrite [← Lentil.and_imp]
          tapply Lentil.wf1_original
          tsplit_ands
          · skip
            tmonotone
            unveil_temporal
            rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
            on_goal 15 =>
              obtain ⟨x, cpu, hx⟩ := h2
              by_cases hxq : x = q
              · subst x
                have hw := tg_erase_ex R cpu (s.todo q) (s'.todo q) (by grind) (by grind) (by grind)
                grind
              · grind (splits := 30)
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            simp -failIfUnchanged only [exists_const] at *
            grind
        thave hS6 : ∀ (R : List processor) (c : processor), ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = MainChoose ⌝ ↝ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = InitiatorDeactivate ⌝ ∨ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = MainHandleInterrupt ⌝ ∨ (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨ ∃ R' : List processor, ⌞ R'.length < R.length ⌟ ∧ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R') ⌝)) by
          tintro R c
          tobtain ⟨hWFo, -, -, -⟩ := hFair c
          tclear * - hNext hWFo
          trevert hNext hWFo
          trewrite [← Lentil.and_imp]
          tapply Lentil.wf1_original
          tsplit_ands
          · skip
            tmonotone
            unveil_temporal
            rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
            on_goal 15 =>
              obtain ⟨x, cpu, hx⟩ := h2
              by_cases hxq : x = q
              · subst x
                have hw := tg_erase_ex R cpu (s.todo q) (s'.todo q) (by grind) (by grind) (by grind)
                grind
              · grind (splits := 30)
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            grind
        thave hS7 : ∀ (R : List processor) (c : processor), ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = MainCheck ⌝ ↝ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = MainChoose ⌝ ∨ (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨ ∃ R' : List processor, ⌞ R'.length < R.length ⌟ ∧ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R') ⌝)) by
          tintro R c
          tobtain ⟨hWFo, -, -, -⟩ := hFair c
          tclear * - hNext hWFo
          trevert hNext hWFo
          trewrite [← Lentil.and_imp]
          tapply Lentil.wf1_original
          tsplit_ands
          · skip
            tmonotone
            unveil_temporal
            rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
            on_goal 15 =>
              obtain ⟨x, cpu, hx⟩ := h2
              by_cases hxq : x = q
              · subst x
                have hw := tg_erase_ex R cpu (s.todo q) (s'.todo q) (by grind) (by grind) (by grind)
                grind
              · grind (splits := 30)
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            grind
        thave hWb : ∀ (R : List processor) (c : processor), ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ⌝ ↝ (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨ ∃ R' : List processor, ⌞ R'.length < R.length ⌟ ∧ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R') ⌝) by
          tintro R c
          tobtain sS0 := hS0 R c
          tobtain sS1 := hS1 R c
          tobtain sS2 := hS2 R c
          tobtain sS3a := hS3a R c
          tobtain sS3b := hS3b R c
          tobtain sS4 := hS4 R c
          tobtain sS5 := hS5 R c
          tobtain sS6 := hS6 R c
          tobtain sS7 := hS7 R c
          thave t1 := tg_or2r ⟨sS1, sS0⟩
          thave t2 := tg_or2r ⟨sS2, t1⟩
          thave t3a := tg_or2r ⟨sS3a, t2⟩
          thave t3b := tg_or2r ⟨sS3b, t2⟩
          thave t4 := tg_or2r ⟨sS4, t3a⟩
          thave t5 := tg_or2r ⟨sS5, t4⟩
          thave t6 := tg_or3r ⟨sS6, t5, t3a⟩
          thave t7 := tg_or2r ⟨sS7, t6⟩
          thave hcov : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ⌝ ⇒ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderLockAction ⌝ ∨ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderDeactivate ⌝ ∨ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderCheck ⌝ ∨ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = MainHandleInterrupt ⌝ ∨ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = ResponderReactivate ⌝ ∨ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ (pc c = InitiatorLockPmap ∨ pc c = InitiatorForSend ∨ pc c = InitiatorCheckCpuPmap ∨ pc c = InitiatorLockAction ∨ pc c = InitiatorSetActionNeeded ∨ pc c = InitiatorUnlockAction ∨ pc c = InitiatorInterrupt ∨ pc c = InitiatorWaitForQuiescence ∨ pc c = InitiatorUpdateEntry ∨ pc c = InitiatorMaybeRefreshOwnTlb ∨ pc c = InitiatorUnlockPmap ∨ pc c = InitiatorReactivate) ⌝ ∨ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = InitiatorDeactivate ⌝ ∨ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = MainChoose ⌝ ∨ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ∧ pc c = MainCheck ⌝) by
            tclear * - h_TlbTodoInv h_TlbPh2Inv_proc_pc
            tmonotone
            unveil_temporal
            obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := h
            have hnb := h_TlbTodoInv q c hq4
            have := pcLabel_EnumClass.complete (s.pc c)
            by_cases hcq : c = q
            · subst hcq; grind
            · have hpc := h_TlbPh2Inv_proc_pc q c hq1 hcq hnb (by grind)
              grind
          thave hc2 := tg_imp hcov
          thave o8 := tg_or_lhs ⟨t6, t7⟩
          thave o7 := tg_or_lhs ⟨t5, o8⟩
          thave o6 := tg_or_lhs ⟨t4, o7⟩
          thave o5 := tg_or_lhs ⟨t3b, o6⟩
          thave o4 := tg_or_lhs ⟨t3a, o5⟩
          thave o3 := tg_or_lhs ⟨t2, o4⟩
          thave o2 := tg_or_lhs ⟨t1, o3⟩
          thave o1 := tg_or_lhs ⟨sS0, o2⟩
          tapply tg_trans ⟨hc2, o1⟩
        thave hWc : ∀ (R : List processor) (c : processor), ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ⌝ ↝ (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨ ∃ R' : List processor, ⌞ R'.length < R.length ⌟ ∧ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R') ⌝) by
          tintro R c
          tobtain ha := hWa R c
          tobtain hb := hWb R c
          thave hcov : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ⌝ ⇒ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c ≠ m ⌝ ∨ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ∧ userpmap c = m ⌝) by
            tclear * -
            tmonotone
            unveil_temporal
            grind
          thave hc2 := tg_imp hcov
          thave hab := tg_or_lhs ⟨ha, hb⟩
          tapply tg_trans ⟨hc2, hab⟩
        thave hWX : ∀ (R : List processor), ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ ↝ (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨ ∃ R' : List processor, ⌞ R'.length < R.length ⌟ ∧ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R') ⌝) by
          tintro R
          tobtain h0 := hW0 R
          thave hex : (∃ c, ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ⌝) ↝ (⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨ ∃ R' : List processor, ⌞ R'.length < R.length ⌟ ∧ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R') ⌝) by
            tapply tg_exists_lhs
            tintro c
            tobtain h := hWc R c
            tassumption
          thave hcov : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ ⇒ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ ∀ x, ¬ todo q x ⌝ ∨ ∃ c, ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ todo q c ⌝) by
            tclear * -
            tmonotone
            unveil_temporal
            by_cases hc : ∃ c, s.todo q c = true
            · grind
            · grind
          thave hc2 := tg_imp hcov
          thave hab := tg_or_lhs ⟨h0, hex⟩
          tapply tg_trans ⟨hc2, hab⟩
        thave hWL : ∀ (R : List processor), ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ ↝ ⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ by
          tapply Lentil.leads_to_lattice (show WellFounded (fun a b : List processor => a.length < b.length) from InvImage.wf List.length Nat.lt_wfRel.wf)
          tintro R
          tobtain h := hWX R
          tassumption
        thave hcov : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ⇒ ∃ R : List processor, ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ by
          tclear * - h_TlbTodoInv hFin
          tmonotone
          unveil_temporal
          rcases ‹∃ L : List processor, _› with ⟨L, hL⟩
          exact ⟨L, by grind⟩
        tapply tg_elim ⟨hWL, hcov⟩
      thave hH5 : ⌜ (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) ∧ writepmap q = m ⌝ ↝ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ by
        thave hL1 : ∀ (R : List processor), ⌜ pc q = InitiatorInterrupt ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ ↝ ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ by
          tintro R
          tobtain ⟨hWFo, -, -, -⟩ := hFair q
          tclear * - hNext hWFo
          trevert hNext hWFo
          trewrite [← Lentil.and_imp]
          tapply Lentil.wf1_original
          tsplit_ands
          · skip
            tmonotone
            unveil_temporal
            rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            grind
        thave hL2 : ∀ (R : List processor), ⌜ pc q = InitiatorUnlockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ ↝ ⌜ pc q = InitiatorInterrupt ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ by
          tintro R
          tobtain ⟨hWFo, -, -, -⟩ := hFair q
          tclear * - hNext hWFo
          trevert hNext hWFo
          trewrite [← Lentil.and_imp]
          tapply Lentil.wf1_original
          tsplit_ands
          · skip
            tmonotone
            unveil_temporal
            rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            grind
        thave hL3 : ∀ (R : List processor), ⌜ pc q = InitiatorSetActionNeeded ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ ↝ ⌜ pc q = InitiatorUnlockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ by
          tintro R
          tobtain ⟨hWFo, -, -, -⟩ := hFair q
          tclear * - hNext hWFo
          trevert hNext hWFo
          trewrite [← Lentil.and_imp]
          tapply Lentil.wf1_original
          tsplit_ands
          · skip
            tmonotone
            unveil_temporal
            rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            grind
        thave hLA0 : ∀ (R : List processor) (c : processor), ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ currentcpu q = c ∧ ¬ (pc c = ResponderRefreshTlb ∨ pc c = ResponderClearActionNeeded ∨ pc c = ResponderUnlockAction) ⌝ ↝ ⌜ pc q = InitiatorSetActionNeeded ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ by
          tintro R c
          thave hP1 : ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ currentcpu q = c ∧ ¬ (pc c = ResponderRefreshTlb ∨ pc c = ResponderClearActionNeeded ∨ pc c = ResponderUnlockAction) ⌝ ⇒ ⌜ plock (userpmap c) ⌝ by
            tclear * - h_TlbMatchInv h_TlbPLInv
            tmonotone
            unveil_temporal
            have := h_TlbMatchInv q
            have := h_TlbPLInv (s.userpmap c)
            grind
          thave hP3 : ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ currentcpu q = c ∧ ¬ (pc c = ResponderRefreshTlb ∨ pc c = ResponderClearActionNeeded ∨ pc c = ResponderUnlockAction) ⌝ ⇒ ⌜ ¬ actionlock c ⌝ by
            tclear * - h_TlbALInv h_TlbMatchInv h_TlbPLUniq
            tmonotone
            unveil_temporal
            have := h_TlbALInv c
            have := h_TlbMatchInv q
            grind
          tobtain ⟨hWFo, -, -, -⟩ := hFair q
          tclear * - hNext hWFo hP1 hP3
          trevert hNext hWFo
          trewrite [← Lentil.and_imp]
          tapply Lentil.wf1_original
          tsplit_ands
          · tclear hP3
            tmonotone
            unveil_temporal
            rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
            all_goals grind (splits := 30)
          · tclear hP3
            tmonotone
            unveil_temporal
            all_goals grind (splits := 30)
          · tclear hP1
            tmonotone
            unveil_temporal
            grind
        thave hLA3 : ∀ (R : List processor) (c : processor), ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ currentcpu q = c ∧ pc c = ResponderRefreshTlb ⌝ ↝ ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ currentcpu q = c ∧ pc c = ResponderClearActionNeeded ⌝ by
          tintro R c
          thave hP1 : ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ currentcpu q = c ∧ pc c = ResponderRefreshTlb ⌝ ⇒ ⌜ actionlock c ⌝ by
            tclear * - h_TlbALInv
            tmonotone
            unveil_temporal
            have := h_TlbALInv c
            grind
          tobtain ⟨hWFo, -, -, -⟩ := hFair c
          tclear * - hNext hWFo hP1
          trevert hNext hWFo
          trewrite [← Lentil.and_imp]
          tapply Lentil.wf1_original
          tsplit_ands
          · skip
            tmonotone
            unveil_temporal
            rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            all_goals grind (splits := 30)
          · tclear hP1
            tmonotone
            unveil_temporal
            grind
        thave hLA2 : ∀ (R : List processor) (c : processor), ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ currentcpu q = c ∧ pc c = ResponderClearActionNeeded ⌝ ↝ ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ currentcpu q = c ∧ pc c = ResponderUnlockAction ⌝ by
          tintro R c
          thave hP1 : ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ currentcpu q = c ∧ pc c = ResponderClearActionNeeded ⌝ ⇒ ⌜ actionlock c ⌝ by
            tclear * - h_TlbALInv
            tmonotone
            unveil_temporal
            have := h_TlbALInv c
            grind
          tobtain ⟨hWFo, -, -, -⟩ := hFair c
          tclear * - hNext hWFo hP1
          trevert hNext hWFo
          trewrite [← Lentil.and_imp]
          tapply Lentil.wf1_original
          tsplit_ands
          · skip
            tmonotone
            unveil_temporal
            rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            all_goals grind (splits := 30)
          · tclear hP1
            tmonotone
            unveil_temporal
            grind
        thave hLA1 : ∀ (R : List processor) (c : processor), ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ currentcpu q = c ∧ pc c = ResponderUnlockAction ⌝ ↝ ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ currentcpu q = c ∧ ¬ (pc c = ResponderRefreshTlb ∨ pc c = ResponderClearActionNeeded ∨ pc c = ResponderUnlockAction) ⌝ by
          tintro R c
          thave hP1 : ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ currentcpu q = c ∧ pc c = ResponderUnlockAction ⌝ ⇒ ⌜ actionlock c ⌝ by
            tclear * - h_TlbALInv
            tmonotone
            unveil_temporal
            have := h_TlbALInv c
            grind
          tobtain ⟨hWFo, -, -, -⟩ := hFair c
          tclear * - hNext hWFo hP1
          trevert hNext hWFo
          trewrite [← Lentil.and_imp]
          tapply Lentil.wf1_original
          tsplit_ands
          · skip
            tmonotone
            unveil_temporal
            rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            all_goals grind (splits := 30)
          · tclear hP1
            tmonotone
            unveil_temporal
            grind
        thave hL4 : ∀ (R : List processor), ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ ↝ ⌜ pc q = InitiatorSetActionNeeded ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ by
          tintro R
          thave hK : ∀ (c : processor), ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ currentcpu q = c ⌝ ↝ ⌜ pc q = InitiatorSetActionNeeded ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ by
            tintro c
            tobtain a0 := hLA0 R c
            tobtain a1 := hLA1 R c
            tobtain a2 := hLA2 R c
            tobtain a3 := hLA3 R c
            thave b1 := tg_trans ⟨a1, a0⟩
            thave b2 := tg_trans ⟨a2, b1⟩
            thave b3 := tg_trans ⟨a3, b2⟩
            thave hcov : ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ currentcpu q = c ⌝ ⇒ (⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ currentcpu q = c ∧ ¬ (pc c = ResponderRefreshTlb ∨ pc c = ResponderClearActionNeeded ∨ pc c = ResponderUnlockAction) ⌝ ∨ ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ currentcpu q = c ∧ pc c = ResponderRefreshTlb ⌝ ∨ ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ currentcpu q = c ∧ pc c = ResponderClearActionNeeded ⌝ ∨ ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ currentcpu q = c ∧ pc c = ResponderUnlockAction ⌝) by
              tclear * -
              tmonotone
              unveil_temporal
              grind
            thave hc2 := tg_imp hcov
            thave o3 := tg_or_lhs ⟨b2, b1⟩
            thave o2 := tg_or_lhs ⟨b3, o3⟩
            thave o1 := tg_or_lhs ⟨a0, o2⟩
            tapply tg_trans ⟨hc2, o1⟩
          thave hcov : ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ ⇒ ∃ c, ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ∧ currentcpu q = c ⌝ by
            tclear * -
            tmonotone
            unveil_temporal
            exact ⟨s.currentcpu q, by grind⟩
          tapply tg_elim ⟨hK, hcov⟩
        thave hL5 : ∀ (R : List processor), ⌜ pc q = InitiatorCheckCpuPmap ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ ↝ (⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ ∨ ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝) by
          tintro R
          tobtain ⟨hWFo, -, -, -⟩ := hFair q
          tclear * - hNext hWFo
          trevert hNext hWFo
          trewrite [← Lentil.and_imp]
          tapply Lentil.wf1_original
          tsplit_ands
          · skip
            tmonotone
            unveil_temporal
            rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            grind
        thave hPsi : ∀ (R : List processor), ⌜ pc q = InitiatorCheckCpuPmap ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ ↝ ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ by
          tintro R
          tobtain l1 := hL1 R
          tobtain l2 := hL2 R
          tobtain l3 := hL3 R
          tobtain l4 := hL4 R
          tobtain l5 := hL5 R
          thave c1 := tg_trans ⟨l2, l1⟩
          thave c2 := tg_trans ⟨l3, c1⟩
          thave c3 := tg_trans ⟨l4, c2⟩
          thave rf : ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ ↝ ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ by
            tapply Lentil.leads_to_refl
          tapply tg_or2 ⟨l5, rf, c3⟩
        thave hL0 : ∀ (R : List processor), ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ ↝ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ∨ ∃ R' : List processor, ⌞ R'.length < R.length ⌟ ∧ ⌜ pc q = InitiatorCheckCpuPmap ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R') ⌝) by
          tintro R
          tobtain ⟨hWFo, -, -, -⟩ := hFair q
          tclear * - hNext hWFo
          trevert hNext hWFo
          trewrite [← Lentil.and_imp]
          tapply Lentil.wf1_original
          tsplit_ands
          · skip
            tmonotone
            unveil_temporal
            rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
            on_goal 8 =>
              obtain ⟨x, cpu, hx⟩ := h2
              by_cases hxq : x = q
              · subst x
                have hw := tg_erase_ex R cpu (s.todo q) (s'.todo q) (by grind) (by grind) (by grind)
                grind
              · grind (splits := 30)
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            on_goal 8 =>
              have hw := tg_erase_ex R w (s.todo q) (s'.todo q) (by grind) (by grind) (by grind)
              grind
            all_goals grind (splits := 30)
          · skip
            tmonotone
            unveil_temporal
            by_cases hc : ∃ c, s.todo q c = true
            · grind
            · grind
        thave hPhiX : ∀ (R : List processor), ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ ↝ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ∨ ∃ R' : List processor, ⌞ R'.length < R.length ⌟ ∧ ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R') ⌝) by
          tintro R
          tobtain l0 := hL0 R
          thave hex : (∃ R' : List processor, ⌞ R'.length < R.length ⌟ ∧ ⌜ pc q = InitiatorCheckCpuPmap ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R') ⌝) ↝ (∃ R' : List processor, ⌞ R'.length < R.length ⌟ ∧ ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R') ⌝) by
            tapply tg_exists
            tintro R'
            tobtain h := hPsi R'
            tassumption
          thave w1 : ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ↝ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ∨ ∃ R' : List processor, ⌞ R'.length < R.length ⌟ ∧ ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R') ⌝) by
            tapply tg_imp
            tclear * -
            tmonotone
            tintro h
            tleft
            tassumption
          thave w2 : (∃ R' : List processor, ⌞ R'.length < R.length ⌟ ∧ ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R') ⌝) ↝ (⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ∨ ∃ R' : List processor, ⌞ R'.length < R.length ⌟ ∧ ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R') ⌝) by
            tapply tg_imp
            tclear * -
            tmonotone
            tintro h
            tright
            tassumption
          thave hex2 := tg_trans ⟨hex, w2⟩
          thave hor := tg_or_lhs ⟨w1, hex2⟩
          tapply tg_trans ⟨l0, hor⟩
        thave hPhiL : ∀ (R : List processor), ⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ ↝ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ by
          tapply Lentil.leads_to_lattice (show WellFounded (fun a b : List processor => a.length < b.length) from InvImage.wf List.length Nat.lt_wfRel.wf)
          tintro R
          tobtain h := hPhiX R
          tassumption
        thave hR : ∀ (R : List processor), ⌜ (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ ↝ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ by
          tintro R
          tobtain l1 := hL1 R
          tobtain l2 := hL2 R
          tobtain l3 := hL3 R
          tobtain l4 := hL4 R
          tobtain ps := hPsi R
          tobtain ph := hPhiL R
          thave e1 := tg_trans ⟨l1, ph⟩
          thave e2 := tg_trans ⟨l2, e1⟩
          thave e3 := tg_trans ⟨l3, e2⟩
          thave e4 := tg_trans ⟨l4, e3⟩
          thave e5 := tg_trans ⟨ps, ph⟩
          thave hcov : ⌜ (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ ⇒ (⌜ pc q = InitiatorForSend ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ ∨ ⌜ pc q = InitiatorCheckCpuPmap ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ ∨ ⌜ pc q = InitiatorLockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ ∨ ⌜ pc q = InitiatorSetActionNeeded ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ ∨ ⌜ pc q = InitiatorUnlockAction ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ ∨ ⌜ pc q = InitiatorInterrupt ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝) by
            tclear * -
            tmonotone
            unveil_temporal
            grind
          thave hc2 := tg_imp hcov
          thave o5 := tg_or_lhs ⟨e2, e1⟩
          thave o4 := tg_or_lhs ⟨e3, o5⟩
          thave o3 := tg_or_lhs ⟨e4, o4⟩
          thave o2 := tg_or_lhs ⟨e5, o3⟩
          thave o1 := tg_or_lhs ⟨ph, o2⟩
          tapply tg_trans ⟨hc2, o1⟩
        thave hcov : ⌜ (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) ∧ writepmap q = m ⌝ ⇒ ∃ R : List processor, ⌜ (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) ∧ writepmap q = m ∧ (∀ x, todo q x → x ∈ R) ⌝ by
          tclear * - h_TlbTodoInv hFin
          tmonotone
          unveil_temporal
          rcases ‹∃ L : List processor, _› with ⟨L, hL⟩
          exact ⟨L, by grind⟩
        tapply tg_elim ⟨hR, hcov⟩
      thave k1 := tg_trans ⟨hH2, hH1⟩
      thave k2 := tg_trans ⟨hH3, k1⟩
      thave k3 := tg_trans ⟨hH4, k2⟩
      thave k4 := tg_trans ⟨hH5, k3⟩
      thave hcov : ⌜ (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt ∨ pc q = InitiatorWaitForQuiescence ∨ pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb ∨ pc q = InitiatorUnlockPmap) ∧ writepmap q = m ⌝ ⇒ (⌜ (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) ∧ writepmap q = m ⌝ ∨ ⌜ pc q = InitiatorWaitForQuiescence ∧ writepmap q = m ⌝ ∨ ⌜ pc q = InitiatorUpdateEntry ∧ writepmap q = m ⌝ ∨ ⌜ pc q = InitiatorMaybeRefreshOwnTlb ∧ writepmap q = m ⌝ ∨ ⌜ pc q = InitiatorUnlockPmap ∧ writepmap q = m ⌝) by
        tclear * -
        tmonotone
        unveil_temporal
        grind
      thave hc2 := tg_imp hcov
      thave o4 := tg_or_lhs ⟨k1, hH1⟩
      thave o3 := tg_or_lhs ⟨k2, o4⟩
      thave o2 := tg_or_lhs ⟨k3, o3⟩
      thave o1 := tg_or_lhs ⟨k4, o2⟩
      tapply tg_trans ⟨hc2, o1⟩
    thave hFree : ∀ (m : pmap), □ ◇ ⌜ ¬ plock m ⌝ by
      tintro m
      thave hq : ∀ (q : processor), ⌜ (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt ∨ pc q = InitiatorWaitForQuiescence ∨ pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb ∨ pc q = InitiatorUnlockPmap) ∧ writepmap q = m ⌝ ↝ ⌜ ¬ plock m ⌝ by
        tintro q
        tobtain h := hHold q m
        thave w : ⌜ pc q = InitiatorReactivate ∧ ¬ plock m ⌝ ⇒ ⌜ ¬ plock m ⌝ by
          tclear * -
          tmonotone
          unveil_temporal
          grind
        thave w2 := tg_imp w
        tapply tg_trans ⟨h, w2⟩
      thave hcov : ⌜ plock m ⌝ ⇒ ∃ q, ⌜ (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt ∨ pc q = InitiatorWaitForQuiescence ∨ pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb ∨ pc q = InitiatorUnlockPmap) ∧ writepmap q = m ⌝ by
        tclear * - h_TlbPLInv
        tmonotone
        unveil_temporal
        grind
      thave hrel := tg_elim ⟨hq, hcov⟩
      thave hneg : (¬ ⌜ plock m ⌝) ⇒ ⌜ ¬ plock m ⌝ by
        tclear * -
        tmonotone
        unveil_temporal
        grind
      tapply tg_inf ⟨hrel, hneg⟩
    thave hA : ⌜ pc p0 = ResponderRefreshTlb ⌝ ↝ ⌜ pc p0 = MainCheck ∨ pc p0 = ResponderClearActionNeeded ⌝ by
      tobtain ⟨hWFo, -, -, -⟩ := hFair p0
      tclear * - hNext hWFo
      trevert hNext hWFo
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      · skip
        tmonotone
        unveil_temporal
        rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
        all_goals grind (splits := 30)
      · skip
        tmonotone
        unveil_temporal
        all_goals grind (splits := 30)
      · skip
        tmonotone
        unveil_temporal
        grind
    thave hB : ∀ (u : pmap), ⌜ pc p0 = ResponderLockAction ∧ userpmap p0 = u ⌝ ↝ ⌜ pc p0 = ResponderRefreshTlb ⌝ by
      tintro u
      tobtain ⟨-, hSFa, hSFb, hSFc⟩ := hFair p0
      tobtain hFu := hFree u
      tclear * - hNext hSFc hFu
      trevert hNext hSFc
      trewrite [← Lentil.and_imp]
      tapply Lentil.sf1_original
      tsplit_ands
      · tclear hFu
        tmonotone
        unveil_temporal
        rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
        all_goals grind (splits := 30)
      · tclear hFu
        tmonotone
        unveil_temporal
        all_goals grind (splits := 30)
      · tmonotone
        tintro hP
        tadvance hFu
        tapply Lentil.now_weaken_to_eventually
        thave hP0 := Lentil.always_weaken hP
        tclear hP
        trevert hFu hP0
        unveil_temporal
        all_goals grind
    thave hC : ⌜ pc p0 = ResponderDeactivate ⌝ ↝ ⌜ pc p0 = ResponderLockAction ⌝ by
      tobtain ⟨hWFo, -, -, -⟩ := hFair p0
      tclear * - hNext hWFo
      trevert hNext hWFo
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      · skip
        tmonotone
        unveil_temporal
        rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
        all_goals grind (splits := 30)
      · skip
        tmonotone
        unveil_temporal
        all_goals grind (splits := 30)
      · skip
        tmonotone
        unveil_temporal
        grind
    thave hD : ⌜ pc p0 = ResponderCheck ⌝ ↝ (⌜ pc p0 = ResponderDeactivate ⌝ ∨ ⌜ pc p0 = MainCheck ∨ pc p0 = ResponderClearActionNeeded ⌝) by
      tobtain ⟨hWFo, -, -, -⟩ := hFair p0
      tclear * - hNext hWFo
      trevert hNext hWFo
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      · skip
        tmonotone
        unveil_temporal
        rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
        all_goals grind (splits := 30)
      · skip
        tmonotone
        unveil_temporal
        all_goals grind (splits := 30)
      · skip
        tmonotone
        unveil_temporal
        grind
    thave hE : ⌜ pc p0 = ResponderReactivate ⌝ ↝ ⌜ pc p0 = ResponderCheck ⌝ by
      tobtain ⟨hWFo, -, -, -⟩ := hFair p0
      tclear * - hNext hWFo
      trevert hNext hWFo
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      · skip
        tmonotone
        unveil_temporal
        rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
        all_goals grind (splits := 30)
      · skip
        tmonotone
        unveil_temporal
        all_goals grind (splits := 30)
      · skip
        tmonotone
        unveil_temporal
        grind
    thave hF : ⌜ pc p0 = ResponderUnlockAction ⌝ ↝ ⌜ pc p0 = ResponderReactivate ⌝ by
      tobtain ⟨hWFo, -, -, -⟩ := hFair p0
      tclear * - hNext hWFo
      trevert hNext hWFo
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      · skip
        tmonotone
        unveil_temporal
        rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
        all_goals grind (splits := 30)
      · skip
        tmonotone
        unveil_temporal
        all_goals grind (splits := 30)
      · skip
        tmonotone
        unveil_temporal
        grind
    thave hG : ⌜ pc p0 = MainHandleInterrupt ⌝ ↝ (⌜ pc p0 = ResponderCheck ⌝ ∨ ⌜ pc p0 = MainCheck ∨ pc p0 = ResponderClearActionNeeded ⌝) by
      tobtain ⟨hWFo, -, -, -⟩ := hFair p0
      tclear * - hNext hWFo
      trevert hNext hWFo
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      · skip
        tmonotone
        unveil_temporal
        rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
        all_goals grind (splits := 30)
      · skip
        tmonotone
        unveil_temporal
        all_goals grind (splits := 30)
      · skip
        tmonotone
        unveil_temporal
        grind
    thave hH : ⌜ pc p0 = InitiatorReactivate ⌝ ↝ ⌜ pc p0 = MainHandleInterrupt ⌝ by
      tobtain ⟨hWFo, -, -, -⟩ := hFair p0
      tclear * - hNext hWFo
      trevert hNext hWFo
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      · skip
        tmonotone
        unveil_temporal
        rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
        all_goals grind (splits := 30)
      · skip
        tmonotone
        unveil_temporal
        all_goals grind (splits := 30)
      · skip
        tmonotone
        unveil_temporal
        grind
    thave hJ : ∀ (w : pmap), ⌜ pc p0 = InitiatorLockPmap ∧ writepmap p0 = w ⌝ ↝ ⌜ pc p0 = InitiatorForSend ⌝ by
      tintro w
      tobtain ⟨-, hSFa, hSFb, hSFc⟩ := hFair p0
      tobtain hFu := hFree w
      tclear * - hNext hSFb hFu
      trevert hNext hSFb
      trewrite [← Lentil.and_imp]
      tapply Lentil.sf1_original
      tsplit_ands
      · tclear hFu
        tmonotone
        unveil_temporal
        rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
        all_goals grind (splits := 30)
      · tclear hFu
        tmonotone
        unveil_temporal
        all_goals grind (splits := 30)
      · tmonotone
        tintro hP
        tadvance hFu
        tapply Lentil.now_weaken_to_eventually
        thave hP0 := Lentil.always_weaken hP
        tclear hP
        trevert hFu hP0
        unveil_temporal
        all_goals grind
    thave hK : ⌜ pc p0 = InitiatorDeactivate ⌝ ↝ ⌜ pc p0 = InitiatorLockPmap ⌝ by
      tobtain ⟨hWFo, -, -, -⟩ := hFair p0
      tclear * - hNext hWFo
      trevert hNext hWFo
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      · skip
        tmonotone
        unveil_temporal
        rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
        all_goals grind (splits := 30)
      · skip
        tmonotone
        unveil_temporal
        all_goals grind (splits := 30)
      · skip
        tmonotone
        unveil_temporal
        simp -failIfUnchanged only [exists_const] at *
        grind
    thave hLc : ⌜ pc p0 = MainChoose ⌝ ↝ (⌜ pc p0 = InitiatorDeactivate ⌝ ∨ ⌜ pc p0 = MainHandleInterrupt ⌝) by
      tobtain ⟨hWFo, -, -, -⟩ := hFair p0
      tclear * - hNext hWFo
      trevert hNext hWFo
      trewrite [← Lentil.and_imp]
      tapply Lentil.wf1_original
      tsplit_ands
      · skip
        tmonotone
        unveil_temporal
        rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
        all_goals grind (splits := 30)
      · skip
        tmonotone
        unveil_temporal
        all_goals grind (splits := 30)
      · skip
        tmonotone
        unveil_temporal
        grind
    thave hM : ⌜ pc p0 = Boot ⌝ ↝ ⌜ pc p0 = MainCheck ⌝ by
      tobtain ⟨-, hSFa, hSFb, hSFc⟩ := hFair p0
      tobtain hFu := hFree default
      tclear * - hNext hSFa hFu
      trevert hNext hSFa
      trewrite [← Lentil.and_imp]
      tapply Lentil.sf1_original
      tsplit_ands
      · tclear hFu
        tmonotone
        unveil_temporal
        rcases ‹(∃ _, _) ∨ _› with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
        all_goals grind (splits := 30)
      · tclear hFu
        tmonotone
        unveil_temporal
        all_goals grind (splits := 30)
      · tmonotone
        tintro hP
        tadvance hFu
        tapply Lentil.now_weaken_to_eventually
        thave hP0 := Lentil.always_weaken hP
        tclear hP
        trevert hFu hP0
        unveil_temporal
        grind
    thave tMC : ⌜ pc p0 = MainCheck ⌝ ↝ ⌜ pc p0 = MainCheck ∨ pc p0 = ResponderClearActionNeeded ⌝ by
      tapply tg_imp
      tclear * -
      tmonotone
      unveil_temporal
      grind
    thave tCAN : ⌜ pc p0 = ResponderClearActionNeeded ⌝ ↝ ⌜ pc p0 = MainCheck ∨ pc p0 = ResponderClearActionNeeded ⌝ by
      tapply tg_imp
      tclear * -
      tmonotone
      unveil_temporal
      grind
    thave hBe : ⌜ pc p0 = ResponderLockAction ⌝ ↝ ⌜ pc p0 = ResponderRefreshTlb ⌝ by
      thave hcov : ⌜ pc p0 = ResponderLockAction ⌝ ⇒ ∃ u, ⌜ pc p0 = ResponderLockAction ∧ userpmap p0 = u ⌝ by
        tclear * -
        tmonotone
        unveil_temporal
        grind
      tapply tg_elim ⟨hB, hcov⟩
    thave tRL := tg_trans ⟨hBe, hA⟩
    thave tRD := tg_trans ⟨hC, tRL⟩
    thave tRC := tg_or2r ⟨hD, tRD⟩
    thave tRR := tg_trans ⟨hE, tRC⟩
    thave tRU := tg_trans ⟨hF, tRR⟩
    thave tMHI := tg_or2r ⟨hG, tRC⟩
    thave tIR := tg_trans ⟨hH, tMHI⟩
    thave tHold : ⌜ (pc p0 = InitiatorForSend ∨ pc p0 = InitiatorCheckCpuPmap ∨ pc p0 = InitiatorLockAction ∨ pc p0 = InitiatorSetActionNeeded ∨ pc p0 = InitiatorUnlockAction ∨ pc p0 = InitiatorInterrupt ∨ pc p0 = InitiatorWaitForQuiescence ∨ pc p0 = InitiatorUpdateEntry ∨ pc p0 = InitiatorMaybeRefreshOwnTlb ∨ pc p0 = InitiatorUnlockPmap) ⌝ ↝ ⌜ pc p0 = MainCheck ∨ pc p0 = ResponderClearActionNeeded ⌝ by
      thave h1 : ∀ (m : pmap), ⌜ (pc p0 = InitiatorForSend ∨ pc p0 = InitiatorCheckCpuPmap ∨ pc p0 = InitiatorLockAction ∨ pc p0 = InitiatorSetActionNeeded ∨ pc p0 = InitiatorUnlockAction ∨ pc p0 = InitiatorInterrupt ∨ pc p0 = InitiatorWaitForQuiescence ∨ pc p0 = InitiatorUpdateEntry ∨ pc p0 = InitiatorMaybeRefreshOwnTlb ∨ pc p0 = InitiatorUnlockPmap) ∧ writepmap p0 = m ⌝ ↝ ⌜ pc p0 = MainCheck ∨ pc p0 = ResponderClearActionNeeded ⌝ by
        tintro m
        tobtain h := hHold p0 m
        thave w : ⌜ pc p0 = InitiatorReactivate ∧ ¬ plock m ⌝ ⇒ ⌜ pc p0 = InitiatorReactivate ⌝ by
          tclear * -
          tmonotone
          unveil_temporal
          grind
        thave w2 := tg_imp w
        thave h2 := tg_trans ⟨h, w2⟩
        tapply tg_trans ⟨h2, tIR⟩
      thave hcov : ⌜ (pc p0 = InitiatorForSend ∨ pc p0 = InitiatorCheckCpuPmap ∨ pc p0 = InitiatorLockAction ∨ pc p0 = InitiatorSetActionNeeded ∨ pc p0 = InitiatorUnlockAction ∨ pc p0 = InitiatorInterrupt ∨ pc p0 = InitiatorWaitForQuiescence ∨ pc p0 = InitiatorUpdateEntry ∨ pc p0 = InitiatorMaybeRefreshOwnTlb ∨ pc p0 = InitiatorUnlockPmap) ⌝ ⇒ ∃ m, ⌜ (pc p0 = InitiatorForSend ∨ pc p0 = InitiatorCheckCpuPmap ∨ pc p0 = InitiatorLockAction ∨ pc p0 = InitiatorSetActionNeeded ∨ pc p0 = InitiatorUnlockAction ∨ pc p0 = InitiatorInterrupt ∨ pc p0 = InitiatorWaitForQuiescence ∨ pc p0 = InitiatorUpdateEntry ∨ pc p0 = InitiatorMaybeRefreshOwnTlb ∨ pc p0 = InitiatorUnlockPmap) ∧ writepmap p0 = m ⌝ by
        tclear * -
        tmonotone
        unveil_temporal
        grind
      tapply tg_elim ⟨h1, hcov⟩
    thave hJe : ⌜ pc p0 = InitiatorLockPmap ⌝ ↝ ⌜ pc p0 = InitiatorForSend ⌝ by
      thave hcov : ⌜ pc p0 = InitiatorLockPmap ⌝ ⇒ ∃ w, ⌜ pc p0 = InitiatorLockPmap ∧ writepmap p0 = w ⌝ by
        tclear * -
        tmonotone
        unveil_temporal
        grind
      tapply tg_elim ⟨hJ, hcov⟩
    thave tFS : ⌜ pc p0 = InitiatorForSend ⌝ ↝ ⌜ pc p0 = MainCheck ∨ pc p0 = ResponderClearActionNeeded ⌝ by
      thave w : ⌜ pc p0 = InitiatorForSend ⌝ ⇒ ⌜ (pc p0 = InitiatorForSend ∨ pc p0 = InitiatorCheckCpuPmap ∨ pc p0 = InitiatorLockAction ∨ pc p0 = InitiatorSetActionNeeded ∨ pc p0 = InitiatorUnlockAction ∨ pc p0 = InitiatorInterrupt ∨ pc p0 = InitiatorWaitForQuiescence ∨ pc p0 = InitiatorUpdateEntry ∨ pc p0 = InitiatorMaybeRefreshOwnTlb ∨ pc p0 = InitiatorUnlockPmap) ⌝ by
        tclear * -
        tmonotone
        unveil_temporal
        grind
      thave w2 := tg_imp w
      tapply tg_trans ⟨w2, tHold⟩
    thave tLP := tg_trans ⟨hJe, tFS⟩
    thave tID := tg_trans ⟨hK, tLP⟩
    thave tMCh := tg_or2 ⟨hLc, tID, tMHI⟩
    thave tBoot := tg_trans ⟨hM, tMC⟩
    thave hcov : ⌜ True ⌝ ⇒ (⌜ pc p0 = Boot ⌝ ∨ ⌜ pc p0 = MainCheck ⌝ ∨ ⌜ pc p0 = MainChoose ⌝ ∨ ⌜ pc p0 = MainHandleInterrupt ⌝ ∨ ⌜ pc p0 = InitiatorDeactivate ⌝ ∨ ⌜ pc p0 = InitiatorLockPmap ⌝ ∨ ⌜ (pc p0 = InitiatorForSend ∨ pc p0 = InitiatorCheckCpuPmap ∨ pc p0 = InitiatorLockAction ∨ pc p0 = InitiatorSetActionNeeded ∨ pc p0 = InitiatorUnlockAction ∨ pc p0 = InitiatorInterrupt ∨ pc p0 = InitiatorWaitForQuiescence ∨ pc p0 = InitiatorUpdateEntry ∨ pc p0 = InitiatorMaybeRefreshOwnTlb ∨ pc p0 = InitiatorUnlockPmap) ⌝ ∨ ⌜ pc p0 = InitiatorReactivate ⌝ ∨ ⌜ pc p0 = ResponderCheck ⌝ ∨ ⌜ pc p0 = ResponderDeactivate ⌝ ∨ ⌜ pc p0 = ResponderLockAction ⌝ ∨ ⌜ pc p0 = ResponderRefreshTlb ⌝ ∨ ⌜ pc p0 = ResponderClearActionNeeded ⌝ ∨ ⌜ pc p0 = ResponderUnlockAction ⌝ ∨ ⌜ pc p0 = ResponderReactivate ⌝) by
      tclear * -
      tmonotone
      unveil_temporal
      have := pcLabel_EnumClass.complete (s.pc p0)
      grind
    thave hc2 := tg_imp hcov
    thave u13 := tg_or_lhs ⟨tRU, tRR⟩
    thave u12 := tg_or_lhs ⟨tCAN, u13⟩
    thave u11 := tg_or_lhs ⟨hA, u12⟩
    thave u10 := tg_or_lhs ⟨tRL, u11⟩
    thave u9 := tg_or_lhs ⟨tRD, u10⟩
    thave u8 := tg_or_lhs ⟨tRC, u9⟩
    thave u7 := tg_or_lhs ⟨tIR, u8⟩
    thave u6 := tg_or_lhs ⟨tHold, u7⟩
    thave u5 := tg_or_lhs ⟨tLP, u6⟩
    thave u4 := tg_or_lhs ⟨tID, u5⟩
    thave u3 := tg_or_lhs ⟨tMHI, u4⟩
    thave u2 := tg_or_lhs ⟨tMCh, u3⟩
    thave u1 := tg_or_lhs ⟨tMC, u2⟩
    thave u0 := tg_or_lhs ⟨tBoot, u1⟩
    thave hAll := tg_trans ⟨hc2, u0⟩
    thave hTrue : □ ⌜ True ⌝ by
      tclear * -
      tmonotone
      unveil_temporal
      all_goals trivial
    tapply tg_inf2 ⟨hAll, hTrue⟩

end ivyTLB
