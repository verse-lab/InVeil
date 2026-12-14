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

-- lemma module TLRules
section
theorem tlr_idx {σ : Type} (p : Lentil.pred σ) (e : Lentil.exec σ) {a b : Nat} (h : a = b)
    (hp : p e a) : p e b := h ▸ hp

theorem tlr_trans {σ : Type} {p q r : Lentil.pred σ} :
    |-tl- ((p ↝ q) → (q ↝ r) → (p ↝ r)) := by
  intro e i h1 h2
  simp only [Lentil.leads_to, Lentil.always, Lentil.tl_implies, Lentil.eventually] at h1 h2 ⊢
  intro k hp
  obtain ⟨k1, hk1⟩ := h1 k hp
  obtain ⟨k2, hk2⟩ := h2 (k + k1) (tlr_idx q e (by omega) hk1)
  exact ⟨k1 + k2, tlr_idx r e (by omega) hk2⟩

theorem tlr_or {σ : Type} {p q r : Lentil.pred σ} :
    |-tl- ((p ↝ r) → (q ↝ r) → ((p ∨ q) ↝ r)) := by
  intro e i h1 h2
  simp only [Lentil.tl_or, Lentil.leads_to, Lentil.always, Lentil.tl_implies,
    Lentil.eventually] at h1 h2 ⊢
  intro k hk
  rcases hk with hp | hq
  · exact h1 k hp
  · exact h2 k hq

theorem tlr_of_imp {σ : Type} {p q : Lentil.pred σ} :
    |-tl- (□ (p → q) → (p ↝ q)) := by
  intro e i h
  simp only [Lentil.leads_to, Lentil.always, Lentil.tl_implies, Lentil.eventually] at h ⊢
  intro k hp
  exact ⟨0, tlr_idx q e (by omega) (h k hp)⟩

theorem tlr_mono {σ : Type} {p p' q q' : Lentil.pred σ} :
    |-tl- ((p ↝ q) → □ (p' → p) → □ (q → q') → (p' ↝ q')) := by
  intro e i h2 h1 h3
  simp only [Lentil.leads_to, Lentil.always, Lentil.tl_implies, Lentil.eventually] at h1 h2 h3 ⊢
  intro k hp
  obtain ⟨k1, hk1⟩ := h2 k (h1 k hp)
  exact ⟨k1, tlr_idx q' e (by omega) (h3 (k + k1) (tlr_idx q e (by omega) hk1))⟩

theorem tlr_exists {σ : Type} {α : Type} {p : α → Lentil.pred σ} {q : Lentil.pred σ} :
    |-tl- ((∀ x, (p x ↝ q)) → ((∃ x, p x) ↝ q)) := by
  intro e i h
  simp only [Lentil.tl_forall, Lentil.tl_exists, Lentil.leads_to, Lentil.always,
    Lentil.tl_implies, Lentil.eventually] at h ⊢
  intro k hk
  obtain ⟨x, hx⟩ := hk
  exact h x k hx

theorem tlr_wf {σ : Type} {p : Nat → Lentil.pred σ} {q : Lentil.pred σ} :
    |-tl- ((∀ n, (p n ↝ (q ∨ ∃ m, ⌞ m < n ⌟ ∧ p m))) → ((∃ n, p n) ↝ q)) := by
  intro e i h
  simp only [Lentil.tl_forall, Lentil.tl_exists, Lentil.tl_and, Lentil.tl_or, Lentil.leads_to,
    Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.pure_pred,
    Lentil.state_pred] at h ⊢
  intro k hk
  obtain ⟨n, hn⟩ := hk
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    obtain ⟨k1, hk1⟩ := h n k hn
    rcases hk1 with hq | ⟨m, hm, hpm⟩
    · exact ⟨k1, hq⟩
    · obtain ⟨k2, hk2⟩ := ih m hm (k + k1) (tlr_idx (p m) e (by omega) hpm)
      exact ⟨k1 + k2, tlr_idx q e (by omega) hk2⟩

theorem tlr_wf1 {σ : Type} {p q : Lentil.pred σ} {N a : Lentil.action σ} :
    |-tl- (□ ⟨N⟩ → 𝒲ℱ a → □ (p ∧ ⟨N⟩ → ◯ p ∨ ◯ q) → □ (p ∧ ⟨N⟩ ∧ ⟨a⟩ → ◯ q) →
      □ (p → Enabled a) → (p ↝ q)) := by
  intro e i hN hF hS hA hE
  simp only [Lentil.tl_and, Lentil.tl_or, Lentil.leads_to, Lentil.always, Lentil.tl_implies,
    Lentil.eventually, Lentil.later, Lentil.weak_fairness] at hN hF hS hA hE ⊢
  intro k hp
  apply Classical.byContradiction
  intro hne
  have hne' : ∀ j, ¬ q e (i + k + j) := fun j hq => hne ⟨j, hq⟩
  have hall : ∀ j, p e (i + (k + j)) := by
    intro j
    induction j with
    | zero => exact tlr_idx p e (by omega) hp
    | succ j ih =>
      rcases hS (k + j) ⟨ih, hN (k + j)⟩ with h1 | h1
      · exact tlr_idx p e (by omega) h1
      · exact absurd (tlr_idx q e (by omega) h1) (hne' (j + 1))
  obtain ⟨k', hk'⟩ := hF k (fun j => tlr_idx _ e (by omega) (hE (k + j) (hall j)))
  have hstep := hA (k + k') ⟨hall k', hN (k + k'), tlr_idx _ e (by omega) hk'⟩
  exact hne' (k' + 1) (tlr_idx q e (by omega) hstep)

theorem tlr_wf1p {σ : Type} {p q : Lentil.pred σ} {N a : Lentil.action σ} :
    |-tl- (□ ⟨N⟩ → 𝒲ℱ a → □ (p ∧ ⟨N⟩ → ◯ p ∨ ◯ q) → □ (p ∧ ⟨N⟩ ∧ ⟨a⟩ → ◯ q) →
      □ (□ p → ◇ □ Enabled a) → (p ↝ q)) := by
  intro e i hN hF hS hA hE
  simp only [Lentil.tl_and, Lentil.tl_or, Lentil.leads_to, Lentil.always, Lentil.tl_implies,
    Lentil.eventually, Lentil.later, Lentil.weak_fairness] at hN hF hS hA hE ⊢
  intro k hp
  apply Classical.byContradiction
  intro hne
  have hne' : ∀ j, ¬ q e (i + k + j) := fun j hq => hne ⟨j, hq⟩
  have hall : ∀ j, p e (i + (k + j)) := by
    intro j
    induction j with
    | zero => exact tlr_idx p e (by omega) hp
    | succ j ih =>
      rcases hS (k + j) ⟨ih, hN (k + j)⟩ with h1 | h1
      · exact tlr_idx p e (by omega) h1
      · exact absurd (tlr_idx q e (by omega) h1) (hne' (j + 1))
  obtain ⟨j1, hj1⟩ := hE k (fun j => tlr_idx p e (by omega) (hall j))
  obtain ⟨k', hk'⟩ := hF (k + j1) (fun j => tlr_idx _ e (by omega) (hj1 j))
  have hstep := hA (k + (j1 + k')) ⟨hall (j1 + k'), hN _, tlr_idx _ e (by omega) hk'⟩
  exact hne' (j1 + k' + 1) (tlr_idx q e (by omega) hstep)

theorem tlr_sf1 {σ : Type} {p q : Lentil.pred σ} {N a : Lentil.action σ} :
    |-tl- (□ ⟨N⟩ → 𝒮ℱ a → □ (p ∧ ⟨N⟩ → ◯ p ∨ ◯ q) → □ (p ∧ ⟨N⟩ ∧ ⟨a⟩ → ◯ q) →
      (p ↝ (q ∨ Enabled a)) → (p ↝ q)) := by
  intro e i hN hF hS hA hE
  simp only [Lentil.tl_and, Lentil.tl_or, Lentil.leads_to, Lentil.always, Lentil.tl_implies,
    Lentil.eventually, Lentil.later, Lentil.strong_fairness] at hN hF hS hA hE ⊢
  intro k hp
  apply Classical.byContradiction
  intro hne
  have hne' : ∀ j, ¬ q e (i + k + j) := fun j hq => hne ⟨j, hq⟩
  have hall : ∀ j, p e (i + (k + j)) := by
    intro j
    induction j with
    | zero => exact tlr_idx p e (by omega) hp
    | succ j ih =>
      rcases hS (k + j) ⟨ih, hN (k + j)⟩ with h1 | h1
      · exact tlr_idx p e (by omega) h1
      · exact absurd (tlr_idx q e (by omega) h1) (hne' (j + 1))
  obtain ⟨k', hk'⟩ := hF k (fun j => by
    obtain ⟨j', hj'⟩ := hE (k + j) (hall j)
    rcases hj' with hq | hen
    · exact absurd (tlr_idx q e (by omega) hq) (hne' (j + j'))
    · exact ⟨j', tlr_idx _ e (by omega) hen⟩)
  have hstep := hA (k + k') ⟨hall k', hN (k + k'), tlr_idx _ e (by omega) hk'⟩
  exact hne' (k' + 1) (tlr_idx q e (by omega) hstep)

theorem tlr_unless {σ : Type} {p q r : Lentil.pred σ} {N : Lentil.action σ} :
    |-tl- (□ ⟨N⟩ → □ (p ∧ ⟨N⟩ → ◯ p ∨ ◯ q) → (p ↝ r) → (p ↝ (q ∨ (p ∧ r)))) := by
  intro e i hN hS hR
  simp only [Lentil.tl_and, Lentil.tl_or, Lentil.leads_to, Lentil.always, Lentil.tl_implies,
    Lentil.eventually, Lentil.later] at hN hS hR ⊢
  intro k hp
  obtain ⟨k1, hk1⟩ := hR k hp
  have key : ∀ j, (∃ j', q e (i + k + j')) ∨ p e (i + (k + j)) := by
    intro j
    induction j with
    | zero => exact Or.inr (tlr_idx p e (by omega) hp)
    | succ j ih =>
      rcases ih with hq | hpj
      · exact Or.inl hq
      · rcases hS (k + j) ⟨hpj, hN (k + j)⟩ with h1 | h1
        · exact Or.inr (tlr_idx p e (by omega) h1)
        · exact Or.inl ⟨j + 1, tlr_idx q e (by omega) h1⟩
  rcases key k1 with ⟨j', hq⟩ | hpk
  · exact ⟨j', Or.inl hq⟩
  · exact ⟨k1, Or.inr ⟨tlr_idx p e (by omega) hpk, hk1⟩⟩

theorem tlr_induct {σ : Type} {p : Lentil.pred σ} :
    |-tl- (p → □ (p → ◯ p) → □ p) := by
  intro e i h0 hS
  simp only [Lentil.always, Lentil.tl_implies, Lentil.later] at hS ⊢
  intro k
  induction k with
  | zero => exact tlr_idx p e (by omega) h0
  | succ k ih => exact tlr_idx p e (by omega) (hS k ih)

theorem tlr_ae {σ : Type} {p q : Lentil.pred σ} :
    |-tl- ((p ↝ q) → □ p → □ ◇ q) := by
  intro e i h2 h1
  simp only [Lentil.leads_to, Lentil.always, Lentil.tl_implies, Lentil.eventually] at h1 h2 ⊢
  intro k
  exact h2 k (h1 k)

theorem tlr_always_later {σ : Type} {p : Lentil.pred σ} :
    |-tl- (□ p → □ ◯ p) := by
  intro e i h
  simp only [Lentil.always, Lentil.later] at h ⊢
  intro k
  exact tlr_idx p e (by omega) (h (k + 1))

theorem tlr_ean {σ : Type} {g : Lentil.pred σ} {R : Nat → Lentil.pred σ} {N a : Lentil.action σ} :
    |-tl- (□ ⟨N⟩ → 𝒲ℱ a → (∀ n, □ (R n ∧ ⟨N⟩ → ◯ (∃ m, ⌞ m ≤ n ⌟ ∧ R m))) →
      □ (∃ n, R n) → □ (Enabled a ∨ ¬ g) →
      (∀ n, □ (g ∧ R n ∧ ⟨N⟩ → ◯ g ∨ ◯ (∃ m, ⌞ m < n ⌟ ∧ R m))) →
      (∀ n, □ (g ∧ R n ∧ ⟨N⟩ ∧ ⟨a⟩ → ◯ (∃ m, ⌞ m < n ⌟ ∧ R m))) → ◇ □ ¬ g) := by
  intro e i hN hF hDec hEx hEn hG hA
  simp only [Lentil.tl_and, Lentil.tl_or, Lentil.tl_not, Lentil.tl_forall, Lentil.tl_exists,
    Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.later, Lentil.weak_fairness,
    Lentil.pure_pred, Lentil.state_pred] at hN hF hDec hEx hEn hG hA ⊢
  have main : ∀ n k, R n e (i + k) → ∃ k1, ∀ k2, ¬ g e (i + k1 + k2) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro k hk
      by_cases hdrop : ∃ j m, m < n ∧ R m e (i + (k + j))
      · obtain ⟨j, m, hm, hRm⟩ := hdrop
        exact ih m hm (k + j) hRm
      · have hstay : ∀ j, R n e (i + (k + j)) := by
          intro j
          induction j with
          | zero => exact tlr_idx (R n) e (by omega) hk
          | succ j ihj =>
            obtain ⟨m, hm, hRm⟩ := hDec n (k + j) ⟨ihj, hN (k + j)⟩
            rcases Nat.lt_or_eq_of_le hm with hlt | heq
            · exact absurd ⟨j + 1, m, hlt, tlr_idx (R m) e (by omega) hRm⟩ hdrop
            · subst heq
              exact tlr_idx (R m) e (by omega) hRm
        refine ⟨k, fun k2 hg => ?_⟩
        have gall : ∀ j, g e (i + (k + (k2 + j))) := by
          intro j
          induction j with
          | zero => exact tlr_idx g e (by omega) hg
          | succ j ihj =>
            rcases hG n (k + (k2 + j)) ⟨ihj, hstay (k2 + j), hN _⟩ with h1 | ⟨m, hm, hRm⟩
            · exact tlr_idx g e (by omega) h1
            · exact absurd ⟨k2 + j + 1, m, hm, tlr_idx (R m) e (by omega) hRm⟩ hdrop
        obtain ⟨k3, hk3⟩ := hF (k + k2) (fun j => by
          rcases hEn (k + (k2 + j)) with hen | hng
          · exact tlr_idx _ e (by omega) hen
          · exact absurd (gall j) hng)
        obtain ⟨m, hm, hRm⟩ := hA n (k + (k2 + k3))
          ⟨gall k3, hstay (k2 + k3), hN _, tlr_idx _ e (by omega) hk3⟩
        exact hdrop ⟨k2 + k3 + 1, m, hm, tlr_idx (R m) e (by omega) hRm⟩
  obtain ⟨n, hn⟩ := hEx 0
  exact main n 0 hn

theorem tlr_sidx {σ : Type} (P : σ → Prop) (e : Lentil.exec σ) {a b : Nat} (h : a = b)
    (hp : P (e a)) : P (e b) := h ▸ hp

theorem tlr_wfr {σ : Type} {P Q : σ → Prop} {r : σ → Nat} :
    |-tl- ((∀ n, (⌜ fun s => P s ∧ r s = n ⌝ ↝ ⌜ fun s => Q s ∨ (P s ∧ r s < n) ⌝)) →
      (⌜ P ⌝ ↝ ⌜ Q ⌝)) := by
  intro e i h
  simp only [Lentil.tl_forall, Lentil.leads_to, Lentil.always, Lentil.tl_implies,
    Lentil.eventually, Lentil.state_pred] at h ⊢
  have H : ∀ n k, P (e (i + k)) → r (e (i + k)) = n → ∃ j, Q (e (i + k + j)) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro k hp hr
      obtain ⟨j, hj⟩ := h n k ⟨hp, hr⟩
      rcases hj with hq | ⟨hp', hlt⟩
      · exact ⟨j, hq⟩
      · obtain ⟨j2, hj2⟩ := ih _ hlt (k + j) (tlr_sidx P e (by omega) hp')
          (tlr_sidx (fun s => r s = r (e (i + k + j))) e (by omega) rfl)
        exact ⟨j + j2, tlr_sidx Q e (by omega) hj2⟩
  intro k hp
  exact H _ k hp rfl

theorem tlr_val {σ α : Type} {p q : Lentil.pred σ} {f : σ → α} :
    |-tl- ((∀ x, ((p ∧ ⌜ fun s => f s = x ⌝) ↝ q)) → (p ↝ q)) := by
  intro e i h
  simp only [Lentil.tl_forall, Lentil.tl_and, Lentil.leads_to, Lentil.always, Lentil.tl_implies,
    Lentil.eventually, Lentil.state_pred] at h ⊢
  intro k hp
  exact h (f (e (i + k))) k ⟨hp, rfl⟩

theorem tlr_split {σ : Type} {p q : Lentil.pred σ} (a : Lentil.pred σ) :
    |-tl- (((p ∧ a) ↝ q) → ((p ∧ ¬ a) ↝ q) → (p ↝ q)) := by
  intro e i h1 h2
  simp only [Lentil.tl_and, Lentil.tl_not, Lentil.leads_to, Lentil.always, Lentil.tl_implies,
    Lentil.eventually] at h1 h2 ⊢
  intro k hp
  by_cases ha : a e (i + k)
  · exact h1 k ⟨hp, ha⟩
  · exact h2 k ⟨hp, ha⟩

theorem tlr_ea_mono {σ : Type} {p q : Lentil.pred σ} :
    |-tl- (◇ □ p → □ (p → q) → ◇ □ q) := by
  intro e i h1 h2
  simp only [Lentil.always, Lentil.tl_implies, Lentil.eventually] at h1 h2 ⊢
  obtain ⟨k, hk⟩ := h1
  exact ⟨k, fun j => tlr_idx q e (by omega) (h2 (k + j) (tlr_idx p e (by omega) (hk j)))⟩

theorem tlr_fin {σ α : Type} {Z : α → σ → Prop} {N : Lentil.action σ} :
    |-tl- (□ ⟨N⟩ → (∀ c, ⌜ Z c ⌝) →
      (∀ c d, □ (⌜ Z c ⌝ ∧ ⌜ Z d ⌝ ∧ ⟨N⟩ → ◯ ⌜ Z c ⌝ ∨ ◯ ⌜ Z d ⌝ ∨ ⌞ c = d ⌟)) →
      □ ⌜ fun s => ∃ l : List α, ∀ c, ¬ Z c s → c ∈ l ⌝) := by
  intro e i hN h0 hS
  simp only [Lentil.tl_forall, Lentil.tl_and, Lentil.tl_or, Lentil.always, Lentil.tl_implies,
    Lentil.later, Lentil.pure_pred, Lentil.state_pred] at hN h0 hS ⊢
  intro k
  induction k with
  | zero => exact ⟨[], fun c hc => absurd (tlr_sidx (Z c) e (by omega) (h0 c)) hc⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih
    by_cases hnew : ∃ c, Z c (e (i + k)) ∧ ¬ Z c (e (i + (k + 1)))
    · obtain ⟨c, hc1, hc2⟩ := hnew
      refine ⟨c :: l, fun d hd => ?_⟩
      by_cases hz : Z d (e (i + k))
      · rcases hS c d k ⟨hc1, hz, hN k⟩ with h1 | h1 | h1
        · exact absurd (tlr_sidx (Z c) e (by omega) h1) hc2
        · exact absurd (tlr_sidx (Z d) e (by omega) h1) hd
        · subst h1
          exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hl d hz)
    · refine ⟨l, fun d hd => hl d (fun hz => hnew ⟨d, hz, ?_⟩)⟩
      exact tlr_sidx (fun s => ¬ Z d s) e (by omega) hd

theorem tlr_pean {σ : Type} {P g : Lentil.pred σ} {r : σ → Nat} {N a b : Lentil.action σ} :
    |-tl- (□ ⟨N⟩ → 𝒲ℱ b → □ (Enabled b ∨ ¬ g) →
      (∀ n, □ (P ∧ ⌜ fun s => r s = n ⌝ ∧ ⟨N⟩ → ◯ ⌜ fun s => r s ≤ n ⌝)) →
      (∀ n, □ (P ∧ g ∧ ⌜ fun s => r s = n ⌝ ∧ ⟨N⟩ → ◯ g ∨ ◯ ⌜ fun s => r s < n ⌝)) →
      (∀ n, □ (P ∧ g ∧ ⌜ fun s => r s = n ⌝ ∧ ⟨N⟩ ∧ ⟨b⟩ → ◯ ⌜ fun s => r s < n ⌝)) →
      □ (P ∧ ¬ g → Enabled a) → □ (□ P → ◇ □ Enabled a)) := by
  intro e i hN hF hEn hDec hG hA hE
  simp only [Lentil.tl_and, Lentil.tl_or, Lentil.tl_not, Lentil.tl_forall,
    Lentil.always, Lentil.tl_implies, Lentil.eventually, Lentil.later, Lentil.weak_fairness,
    Lentil.state_pred] at hN hF hEn hDec hG hA hE ⊢
  intro t hP
  have hPa : ∀ j, P e (i + (t + j)) := fun j => tlr_idx P e (by omega) (hP j)
  have main : ∀ n k, r (e (i + (t + k))) = n → ∃ k1, ∀ k2, ¬ g e (i + (t + (k1 + k2))) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro k hk
      by_cases hdrop : ∃ j, r (e (i + (t + (k + j)))) < n
      · obtain ⟨j, hj⟩ := hdrop
        exact ih _ hj (k + j) rfl
      · have hge : ∀ j, n ≤ r (e (i + (t + (k + j)))) :=
          fun j => Nat.le_of_not_lt (fun h => hdrop ⟨j, h⟩)
        have hstay : ∀ j, r (e (i + (t + (k + j)))) = n := by
          intro j
          induction j with
          | zero => exact tlr_sidx (fun s => r s = n) e (by omega) hk
          | succ j ihj =>
            have h1 : r (e (i + (t + (k + (j + 1))))) ≤ n := tlr_sidx (fun s => r s ≤ n) e
              (show i + (t + (k + j)) + 1 = i + (t + (k + (j + 1))) by omega)
              (hDec n (t + (k + j)) ⟨hPa _, ihj, hN _⟩)
            have h2 := hge (j + 1)
            omega
        refine ⟨k, fun k2 hg => ?_⟩
        have gall : ∀ j, g e (i + (t + (k + (k2 + j)))) := by
          intro j
          induction j with
          | zero => exact tlr_idx g e (by omega) hg
          | succ j ihj =>
            rcases hG n (t + (k + (k2 + j))) ⟨hPa _, ihj, hstay (k2 + j), hN _⟩ with h1 | h1
            · exact tlr_idx g e (by omega) h1
            · exact absurd ⟨k2 + j + 1, tlr_sidx (fun s => r s < n) e (by omega) h1⟩ hdrop
        obtain ⟨k3, hk3⟩ := hF (t + (k + k2)) (fun j => by
          rcases hEn (t + (k + (k2 + j))) with hen | hng
          · exact tlr_idx _ e (by omega) hen
          · exact absurd (gall j) hng)
        have hx := hA n (t + (k + (k2 + k3)))
          ⟨hPa _, gall k3, hstay (k2 + k3), hN _, tlr_idx _ e (by omega) hk3⟩
        exact hdrop ⟨k2 + k3 + 1, tlr_sidx (fun s => r s < n) e (by omega) hx⟩
  obtain ⟨k1, hk1⟩ := main _ 0 rfl
  exact ⟨k1, fun k2 => tlr_idx _ e (by omega)
    (hE (t + (k1 + k2)) ⟨hPa (k1 + k2), hk1 k2⟩)⟩
end

-- lemma module TLList
section
theorem cnt_ite {α : Type} (l : List α) (P : Prop) [Decidable P] (g f : α → Bool) :
    l.countP (fun c => if P then g c else f c) = if P then l.countP g else l.countP f := by
  by_cases hP : P <;> simp [hP]

theorem cnt_and_sel {α : Type} [DecidableEq α] (l : List α) (P : Prop) [Decidable P] (x : α)
    (f : α → Bool) :
    l.countP (fun c => if P ∧ x = c then false else f c) =
      if P then l.countP (fun c => if x = c then false else f c) else l.countP f := by
  by_cases hP : P <;> simp [hP]

theorem cnt_le_of {α : Type} (l : List α) (f g : α → Bool) (h : ∀ c, g c = true → f c = true) :
    l.countP g ≤ l.countP f := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    rw [List.countP_cons, List.countP_cons]
    by_cases hg : g y = true
    · have hf := h y hg
      rw [if_pos hg, if_pos hf]
      omega
    · rw [if_neg hg]
      split <;> omega

theorem cnt_lt_of {α : Type} (l : List α) (f g : α → Bool) (h : ∀ c, g c = true → f c = true)
    (x : α) (hx : x ∈ l) (hfx : f x = true) (hgx : ¬ g x = true) :
    l.countP g < l.countP f := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hx with hxy | hx'
    · subst hxy
      have := cnt_le_of ys f g h
      rw [if_neg hgx, if_pos hfx]
      omega
    · have := ih hx'
      by_cases hg : g y = true
      · rw [if_pos hg, if_pos (h y hg)]
        omega
      · rw [if_neg hg]
        split <;> omega

theorem cnt_drop_le {α : Type} [DecidableEq α] (l : List α) (x : α) (f : α → Bool) :
    l.countP (fun c => if x = c then false else f c) ≤ l.countP f :=
  cnt_le_of l f _ (fun c hc => by by_cases h : x = c <;> simp_all)

theorem cnt_drop_lt {α : Type} [DecidableEq α] (l : List α) (x : α) (f : α → Bool)
    (hx : x ∈ l) (hf : f x = true) :
    l.countP (fun c => if x = c then false else f c) < l.countP f :=
  cnt_lt_of l f _ (fun c hc => by by_cases h : x = c <;> simp_all) x hx hf (by simp)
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

-- The model's safety property NoError (error = false) follows from TlbNoError in one state.
derive [NoError] from [TlbNoError]
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- lemma module TLCnt
section
def tdrop {α : Type} [DecidableEq α] (x : α) (f : α → Bool) : α → Bool :=
  fun c => if x = c then false else f c

theorem cnt_sel {α : Type} [DecidableEq α] (l : List α) (P : Prop) [Decidable P] (x : α)
    (f : α → Bool) :
    l.countP (fun c => if P ∧ x = c then false else f c) =
      if P then l.countP (tdrop x f) else l.countP f := by
  by_cases hP : P
  · rw [if_pos hP]
    unfold tdrop
    congr 1
    funext c
    simp [hP]
  · rw [if_neg hP]
    congr 1
    funext c
    simp [hP]

theorem cnt_fold {α : Type} [DecidableEq α] (l : List α) (x : α) (f : α → Bool) :
    l.countP (fun c => if x = c then false else f c) = l.countP (tdrop x f) := rfl

theorem tdrop_le {α : Type} [DecidableEq α] (l : List α) (x : α) (f : α → Bool) :
    l.countP (tdrop x f) ≤ l.countP f := cnt_drop_le l x f

theorem tdrop_lt {α : Type} [DecidableEq α] (l : List α) (x : α) (f : α → Bool)
    (hx : x ∈ l) (hf : f x = true) : l.countP (tdrop x f) < l.countP f :=
  cnt_drop_lt l x f hx hf
end

-- lemma module TLBase
section
veil_temporal_def fairB := ∀ p, (𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p ∨ ReactivateResponder p) ∧
    𝒮ℱ (BootProcessor p) ∧ 𝒮ℱ (AcquirePmapLock p) ∧ 𝒮ℱ (AcquireResponderActionLock p))

veil_temporal_lemma bMainChoose (p : processor) :
    (□ ⟨NextStep⟩ ∧ fairB) |-tl- (⌜ pc p = MainChoose ⌝ ↝ ⌜ pc p = InitiatorDeactivate ∨ pc p = MainHandleInterrupt ⌝) := by
  tstart hNext hFair
  tunfold fairB at hFair
  tspecialize hFair p
  trcases hFair with ⟨hW, -, -, -⟩
  thave h1 : □ (⌜ pc p = MainChoose ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc p = MainChoose ⌝ ∨ ◯ ⌜ pc p = InitiatorDeactivate ∨ pc p = MainHandleInterrupt ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  tapply tlr_wf1 hNext hW h1
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  · tclear * -
    tmonotone
    unveil_temporal
    grind

veil_temporal_lemma bDeactivate (p : processor) :
    (□ ⟨NextStep⟩ ∧ fairB) |-tl- (⌜ pc p = InitiatorDeactivate ⌝ ↝ ⌜ pc p = InitiatorLockPmap ⌝) := by
  tstart hNext hFair
  tunfold fairB at hFair
  tspecialize hFair p
  trcases hFair with ⟨hW, -, -, -⟩
  thave h1 : □ (⌜ pc p = InitiatorDeactivate ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc p = InitiatorDeactivate ⌝ ∨ ◯ ⌜ pc p = InitiatorLockPmap ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  tapply tlr_wf1 hNext hW h1
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  · tclear * -
    tmonotone
    unveil_temporal
    grind

veil_temporal_lemma bMHI (p : processor) :
    (□ ⟨NextStep⟩ ∧ fairB) |-tl- (⌜ pc p = MainHandleInterrupt ⌝ ↝ ⌜ pc p = ResponderCheck ∨ pc p = MainCheck ⌝) := by
  tstart hNext hFair
  tunfold fairB at hFair
  tspecialize hFair p
  trcases hFair with ⟨hW, -, -, -⟩
  thave h1 : □ (⌜ pc p = MainHandleInterrupt ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc p = MainHandleInterrupt ⌝ ∨ ◯ ⌜ pc p = ResponderCheck ∨ pc p = MainCheck ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  tapply tlr_wf1 hNext hW h1
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  · tclear * -
    tmonotone
    unveil_temporal
    grind

veil_temporal_lemma bRCheck (p : processor) :
    (□ ⟨NextStep⟩ ∧ fairB) |-tl- (⌜ pc p = ResponderCheck ⌝ ↝ ⌜ pc p = ResponderDeactivate ∨ pc p = MainCheck ⌝) := by
  tstart hNext hFair
  tunfold fairB at hFair
  tspecialize hFair p
  trcases hFair with ⟨hW, -, -, -⟩
  thave h1 : □ (⌜ pc p = ResponderCheck ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc p = ResponderCheck ⌝ ∨ ◯ ⌜ pc p = ResponderDeactivate ∨ pc p = MainCheck ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  tapply tlr_wf1 hNext hW h1
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  · tclear * -
    tmonotone
    unveil_temporal
    grind

veil_temporal_lemma bRDeact (p : processor) :
    (□ ⟨NextStep⟩ ∧ fairB) |-tl- (⌜ pc p = ResponderDeactivate ⌝ ↝ ⌜ pc p = ResponderLockAction ⌝) := by
  tstart hNext hFair
  tunfold fairB at hFair
  tspecialize hFair p
  trcases hFair with ⟨hW, -, -, -⟩
  thave h1 : □ (⌜ pc p = ResponderDeactivate ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc p = ResponderDeactivate ⌝ ∨ ◯ ⌜ pc p = ResponderLockAction ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  tapply tlr_wf1 hNext hW h1
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  · tclear * -
    tmonotone
    unveil_temporal
    grind

veil_temporal_lemma bRRefresh (p : processor) :
    (□ ⟨NextStep⟩ ∧ fairB) |-tl- (⌜ pc p = ResponderRefreshTlb ⌝ ↝ ⌜ pc p = ResponderClearActionNeeded ⌝) := by
  tstart hNext hFair
  tunfold fairB at hFair
  tspecialize hFair p
  trcases hFair with ⟨hW, -, -, -⟩
  thave h1 : □ (⌜ pc p = ResponderRefreshTlb ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc p = ResponderRefreshTlb ⌝ ∨ ◯ ⌜ pc p = ResponderClearActionNeeded ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  tapply tlr_wf1 hNext hW h1
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  · tclear * -
    tmonotone
    unveil_temporal
    grind

veil_temporal_lemma bRClear (p : processor) :
    (□ ⟨NextStep⟩ ∧ fairB) |-tl- (⌜ pc p = ResponderClearActionNeeded ⌝ ↝ ⌜ pc p = ResponderUnlockAction ⌝) := by
  tstart hNext hFair
  tunfold fairB at hFair
  tspecialize hFair p
  trcases hFair with ⟨hW, -, -, -⟩
  thave h1 : □ (⌜ pc p = ResponderClearActionNeeded ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc p = ResponderClearActionNeeded ⌝ ∨ ◯ ⌜ pc p = ResponderUnlockAction ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  tapply tlr_wf1 hNext hW h1
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  · tclear * -
    tmonotone
    unveil_temporal
    grind

veil_temporal_lemma bRUnlock (p : processor) :
    (□ ⟨NextStep⟩ ∧ fairB) |-tl- (⌜ pc p = ResponderUnlockAction ⌝ ↝ ⌜ pc p = ResponderReactivate ∧ ¬ actionlock p ⌝) := by
  tstart hNext hFair
  tunfold fairB at hFair
  tspecialize hFair p
  trcases hFair with ⟨hW, -, -, -⟩
  thave h1 : □ (⌜ pc p = ResponderUnlockAction ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc p = ResponderUnlockAction ⌝ ∨ ◯ ⌜ pc p = ResponderReactivate ∧ ¬ actionlock p ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  tapply tlr_wf1 hNext hW h1
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  · tclear * -
    tmonotone
    unveil_temporal
    grind

veil_temporal_lemma bRReact (p : processor) :
    (□ ⟨NextStep⟩ ∧ fairB) |-tl- (⌜ pc p = ResponderReactivate ⌝ ↝ ⌜ pc p = ResponderCheck ⌝) := by
  tstart hNext hFair
  tunfold fairB at hFair
  tspecialize hFair p
  trcases hFair with ⟨hW, -, -, -⟩
  thave h1 : □ (⌜ pc p = ResponderReactivate ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc p = ResponderReactivate ⌝ ∨ ◯ ⌜ pc p = ResponderCheck ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  tapply tlr_wf1 hNext hW h1
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  · tclear * -
    tmonotone
    unveil_temporal
    grind

veil_temporal_lemma bIReact (p : processor) :
    (□ ⟨NextStep⟩ ∧ fairB) |-tl- (⌜ pc p = InitiatorReactivate ⌝ ↝ ⌜ pc p = MainHandleInterrupt ⌝) := by
  tstart hNext hFair
  tunfold fairB at hFair
  tspecialize hFair p
  trcases hFair with ⟨hW, -, -, -⟩
  thave h1 : □ (⌜ pc p = InitiatorReactivate ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc p = InitiatorReactivate ⌝ ∨ ◯ ⌜ pc p = MainHandleInterrupt ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  tapply tlr_wf1 hNext hW h1
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  · tclear * -
    tmonotone
    unveil_temporal
    grind

veil_temporal_lemma bUpd (p : processor) (m : pmap) :
    (□ ⟨NextStep⟩ ∧ fairB) |-tl- (⌜ pc p = InitiatorUpdateEntry ∧ writepmap p = m ⌝ ↝ ⌜ pc p = InitiatorMaybeRefreshOwnTlb ∧ writepmap p = m ⌝) := by
  tstart hNext hFair
  tunfold fairB at hFair
  tspecialize hFair p
  trcases hFair with ⟨hW, -, -, -⟩
  thave h1 : □ (⌜ pc p = InitiatorUpdateEntry ∧ writepmap p = m ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc p = InitiatorUpdateEntry ∧ writepmap p = m ⌝ ∨ ◯ ⌜ pc p = InitiatorMaybeRefreshOwnTlb ∧ writepmap p = m ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  tapply tlr_wf1 hNext hW h1
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  · tclear * -
    tmonotone
    unveil_temporal
    grind

veil_temporal_lemma bMaybe (p : processor) (m : pmap) :
    (□ ⟨NextStep⟩ ∧ fairB) |-tl- (⌜ pc p = InitiatorMaybeRefreshOwnTlb ∧ writepmap p = m ⌝ ↝ ⌜ pc p = InitiatorUnlockPmap ∧ writepmap p = m ⌝) := by
  tstart hNext hFair
  tunfold fairB at hFair
  tspecialize hFair p
  trcases hFair with ⟨hW, -, -, -⟩
  thave h1 : □ (⌜ pc p = InitiatorMaybeRefreshOwnTlb ∧ writepmap p = m ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc p = InitiatorMaybeRefreshOwnTlb ∧ writepmap p = m ⌝ ∨ ◯ ⌜ pc p = InitiatorUnlockPmap ∧ writepmap p = m ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  tapply tlr_wf1 hNext hW h1
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  · tclear * -
    tmonotone
    unveil_temporal
    grind

veil_temporal_lemma bUnlockP (p : processor) (m : pmap) :
    (□ ⟨NextStep⟩ ∧ fairB) |-tl- (⌜ pc p = InitiatorUnlockPmap ∧ writepmap p = m ⌝ ↝ ⌜ pc p = InitiatorReactivate ∧ ¬ plock m ⌝) := by
  tstart hNext hFair
  tunfold fairB at hFair
  tspecialize hFair p
  trcases hFair with ⟨hW, -, -, -⟩
  thave h1 : □ (⌜ pc p = InitiatorUnlockPmap ∧ writepmap p = m ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc p = InitiatorUnlockPmap ∧ writepmap p = m ⌝ ∨ ◯ ⌜ pc p = InitiatorReactivate ∧ ¬ plock m ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  tapply tlr_wf1 hNext hW h1
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  · tclear * -
    tmonotone
    unveil_temporal
    grind

veil_temporal_lemma bRelease (c : processor) :
    (□ ⟨NextStep⟩ ∧ fairB) |-tl-
      ((⌜ pc c = ResponderRefreshTlb ⌝ ∨ ⌜ pc c = ResponderClearActionNeeded ⌝ ∨ ⌜ pc c = ResponderUnlockAction ⌝) ↝ ⌜ ¬ actionlock c ⌝) := by
  tstart hNext hFair
  thave_veil_temporal_lemma h1 := bRRefresh c ⟨hNext, hFair⟩
  thave_veil_temporal_lemma h2 := bRClear c ⟨hNext, hFair⟩
  thave_veil_temporal_lemma h3 := bRUnlock c ⟨hNext, hFair⟩
  thave h3' : ⌜ pc c = ResponderUnlockAction ⌝ ↝ ⌜ ¬ actionlock c ⌝ by
    tapply tlr_mono h3
    tsplit_ands
    · tclear * -
      tmonotone
      unveil_temporal
      grind
    · tclear * -
      tmonotone
      unveil_temporal
      grind
  thave h2' := tlr_trans h2 h3'
  thave h1' := tlr_trans h1 h2'
  thave h23 := tlr_or h2' h3'
  tapply tlr_or h1' h23
end

-- lemma module TLLoop
section
veil_temporal_def fairL := ∀ p, (𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p ∨ ReactivateResponder p) ∧
    𝒮ℱ (BootProcessor p) ∧ 𝒮ℱ (AcquirePmapLock p) ∧ 𝒮ℱ (AcquireResponderActionLock p))

veil_temporal_lemma lForSend (h : processor) (m : pmap) (l : List processor) (n : Nat) :
    (□ ⟨NextStep⟩ ∧ fairL) |-tl- (⌜ pc h = InitiatorForSend ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) = n ⌝ ↝ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m) ∨ (((pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt) ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (6 * (List.countP (todo h) l) + (if pc h = InitiatorCheckCpuPmap then 5 else if pc h = InitiatorLockAction then 4 else if pc h = InitiatorSetActionNeeded then 3 else if pc h = InitiatorUnlockAction then 2 else if pc h = InitiatorInterrupt then 1 else 0)) < n) ⌝) := by
  tstart hNext hFair
  tunfold fairL at hFair
  tspecialize hFair h
  trcases hFair with ⟨hW, -, -, -⟩
  thave h1 : □ (⌜ pc h = InitiatorForSend ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) = n ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc h = InitiatorForSend ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) = n ⌝ ∨ ◯ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m) ∨ (((pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt) ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (6 * (List.countP (todo h) l) + (if pc h = InitiatorCheckCpuPmap then 5 else if pc h = InitiatorLockAction then 4 else if pc h = InitiatorSetActionNeeded then 3 else if pc h = InitiatorUnlockAction then 2 else if pc h = InitiatorInterrupt then 1 else 0)) < n) ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals first
      | (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])
      | (intro hpc htd; by_cases hph : p = h; (subst hph; have hlt := tdrop_lt l cpu _ (by grind) htd; (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])); (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le]))
  tapply tlr_wf1 hNext hW h1
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals first
      | (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])
      | (intro hpc htd; have hlt := tdrop_lt l w _ (by grind) htd; (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le]))
  · tclear * -
    tmonotone
    unveil_temporal
    grind

veil_temporal_lemma lCheck (h : processor) (m : pmap) (l : List processor) (n : Nat) :
    (□ ⟨NextStep⟩ ∧ fairL) |-tl- (⌜ pc h = InitiatorCheckCpuPmap ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) + 5 = n ⌝ ↝ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m) ∨ (((pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt) ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (6 * (List.countP (todo h) l) + (if pc h = InitiatorCheckCpuPmap then 5 else if pc h = InitiatorLockAction then 4 else if pc h = InitiatorSetActionNeeded then 3 else if pc h = InitiatorUnlockAction then 2 else if pc h = InitiatorInterrupt then 1 else 0)) < n) ⌝) := by
  tstart hNext hFair
  tunfold fairL at hFair
  tspecialize hFair h
  trcases hFair with ⟨hW, -, -, -⟩
  thave h1 : □ (⌜ pc h = InitiatorCheckCpuPmap ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) + 5 = n ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc h = InitiatorCheckCpuPmap ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) + 5 = n ⌝ ∨ ◯ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m) ∨ (((pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt) ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (6 * (List.countP (todo h) l) + (if pc h = InitiatorCheckCpuPmap then 5 else if pc h = InitiatorLockAction then 4 else if pc h = InitiatorSetActionNeeded then 3 else if pc h = InitiatorUnlockAction then 2 else if pc h = InitiatorInterrupt then 1 else 0)) < n) ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals first
      | (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])
      | (intro hpc htd; by_cases hph : p = h; (subst hph; have hlt := tdrop_lt l cpu _ (by grind) htd; (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])); (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le]))
  tapply tlr_wf1 hNext hW h1
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals first
      | (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])
      | (intro hpc htd; have hlt := tdrop_lt l w _ (by grind) htd; (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le]))
  · tclear * -
    tmonotone
    unveil_temporal
    grind

veil_temporal_lemma lSetAN (h : processor) (m : pmap) (l : List processor) (n : Nat) :
    (□ ⟨NextStep⟩ ∧ fairL) |-tl- (⌜ pc h = InitiatorSetActionNeeded ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) + 3 = n ⌝ ↝ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m) ∨ (((pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt) ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (6 * (List.countP (todo h) l) + (if pc h = InitiatorCheckCpuPmap then 5 else if pc h = InitiatorLockAction then 4 else if pc h = InitiatorSetActionNeeded then 3 else if pc h = InitiatorUnlockAction then 2 else if pc h = InitiatorInterrupt then 1 else 0)) < n) ⌝) := by
  tstart hNext hFair
  tunfold fairL at hFair
  tspecialize hFair h
  trcases hFair with ⟨hW, -, -, -⟩
  thave h1 : □ (⌜ pc h = InitiatorSetActionNeeded ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) + 3 = n ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc h = InitiatorSetActionNeeded ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) + 3 = n ⌝ ∨ ◯ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m) ∨ (((pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt) ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (6 * (List.countP (todo h) l) + (if pc h = InitiatorCheckCpuPmap then 5 else if pc h = InitiatorLockAction then 4 else if pc h = InitiatorSetActionNeeded then 3 else if pc h = InitiatorUnlockAction then 2 else if pc h = InitiatorInterrupt then 1 else 0)) < n) ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals first
      | (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])
      | (intro hpc htd; by_cases hph : p = h; (subst hph; have hlt := tdrop_lt l cpu _ (by grind) htd; (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])); (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le]))
  tapply tlr_wf1 hNext hW h1
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals first
      | (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])
      | (intro hpc htd; have hlt := tdrop_lt l w _ (by grind) htd; (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le]))
  · tclear * -
    tmonotone
    unveil_temporal
    grind

veil_temporal_lemma lUnlockA (h : processor) (m : pmap) (l : List processor) (n : Nat) :
    (□ ⟨NextStep⟩ ∧ fairL) |-tl- (⌜ pc h = InitiatorUnlockAction ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) + 2 = n ⌝ ↝ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m) ∨ (((pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt) ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (6 * (List.countP (todo h) l) + (if pc h = InitiatorCheckCpuPmap then 5 else if pc h = InitiatorLockAction then 4 else if pc h = InitiatorSetActionNeeded then 3 else if pc h = InitiatorUnlockAction then 2 else if pc h = InitiatorInterrupt then 1 else 0)) < n) ⌝) := by
  tstart hNext hFair
  tunfold fairL at hFair
  tspecialize hFair h
  trcases hFair with ⟨hW, -, -, -⟩
  thave h1 : □ (⌜ pc h = InitiatorUnlockAction ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) + 2 = n ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc h = InitiatorUnlockAction ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) + 2 = n ⌝ ∨ ◯ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m) ∨ (((pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt) ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (6 * (List.countP (todo h) l) + (if pc h = InitiatorCheckCpuPmap then 5 else if pc h = InitiatorLockAction then 4 else if pc h = InitiatorSetActionNeeded then 3 else if pc h = InitiatorUnlockAction then 2 else if pc h = InitiatorInterrupt then 1 else 0)) < n) ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals first
      | (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])
      | (intro hpc htd; by_cases hph : p = h; (subst hph; have hlt := tdrop_lt l cpu _ (by grind) htd; (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])); (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le]))
  tapply tlr_wf1 hNext hW h1
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals first
      | (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])
      | (intro hpc htd; have hlt := tdrop_lt l w _ (by grind) htd; (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le]))
  · tclear * -
    tmonotone
    unveil_temporal
    grind

veil_temporal_lemma lInterrupt (h : processor) (m : pmap) (l : List processor) (n : Nat) :
    (□ ⟨NextStep⟩ ∧ fairL) |-tl- (⌜ pc h = InitiatorInterrupt ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) + 1 = n ⌝ ↝ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m) ∨ (((pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt) ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (6 * (List.countP (todo h) l) + (if pc h = InitiatorCheckCpuPmap then 5 else if pc h = InitiatorLockAction then 4 else if pc h = InitiatorSetActionNeeded then 3 else if pc h = InitiatorUnlockAction then 2 else if pc h = InitiatorInterrupt then 1 else 0)) < n) ⌝) := by
  tstart hNext hFair
  tunfold fairL at hFair
  tspecialize hFair h
  trcases hFair with ⟨hW, -, -, -⟩
  thave h1 : □ (⌜ pc h = InitiatorInterrupt ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) + 1 = n ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc h = InitiatorInterrupt ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) + 1 = n ⌝ ∨ ◯ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m) ∨ (((pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt) ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (6 * (List.countP (todo h) l) + (if pc h = InitiatorCheckCpuPmap then 5 else if pc h = InitiatorLockAction then 4 else if pc h = InitiatorSetActionNeeded then 3 else if pc h = InitiatorUnlockAction then 2 else if pc h = InitiatorInterrupt then 1 else 0)) < n) ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals first
      | (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])
      | (intro hpc htd; by_cases hph : p = h; (subst hph; have hlt := tdrop_lt l cpu _ (by grind) htd; (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])); (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le]))
  tapply tlr_wf1 hNext hW h1
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals first
      | (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])
      | (intro hpc htd; have hlt := tdrop_lt l w _ (by grind) htd; (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le]))
  · tclear * -
    tmonotone
    unveil_temporal
    grind

veil_temporal_lemma lLockAction (h : processor) (m : pmap) (l : List processor) (n : Nat) :
    (□ ⟨NextStep⟩ ∧ fairL ∧ □ ⌜ ∀ c : processor, actionlock c ↔ ((pc c = ResponderRefreshTlb ∨ pc c = ResponderClearActionNeeded ∨ pc c = ResponderUnlockAction) ∨ ∃ q : processor, (pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction) ∧ currentcpu q = c) ⌝ ∧ □ ⌜ ∀ q : processor, (pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) → userpmap (currentcpu q) = writepmap q ⌝ ∧ □ ⌜ ∀ p q : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) → (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt ∨ pc q = InitiatorWaitForQuiescence ∨ pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb ∨ pc q = InitiatorUnlockPmap) → writepmap p = writepmap q → p = q ⌝ ∧ □ ⌜ ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m ⌝) |-tl- (⌜ pc h = InitiatorLockAction ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) + 4 = n ⌝ ↝ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m) ∨ (((pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt) ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (6 * (List.countP (todo h) l) + (if pc h = InitiatorCheckCpuPmap then 5 else if pc h = InitiatorLockAction then 4 else if pc h = InitiatorSetActionNeeded then 3 else if pc h = InitiatorUnlockAction then 2 else if pc h = InitiatorInterrupt then 1 else 0)) < n) ⌝) := by
  tstart hNext hFair hAL hMatch hPLU hPL
  tunfold fairL at hFair
  thave hC : ∀ c : processor, ((⌜ pc h = InitiatorLockAction ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) + 4 = n ⌝ ∧ ⌜ currentcpu h = c ⌝) ↝ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m) ∨ (((pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt) ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (6 * (List.countP (todo h) l) + (if pc h = InitiatorCheckCpuPmap then 5 else if pc h = InitiatorLockAction then 4 else if pc h = InitiatorSetActionNeeded then 3 else if pc h = InitiatorUnlockAction then 2 else if pc h = InitiatorInterrupt then 1 else 0)) < n) ⌝) by
    tintro c
    thave_veil_temporal_lemma hB := bRelease c ⟨hNext, hFair⟩
    thave hId : ⌜ ¬ actionlock c ⌝ ↝ ⌜ ¬ actionlock c ⌝ by
      tapply tlr_of_imp
      tclear * -
      tmonotone
      tintro x
      tassumption
    thave hB2 := tlr_or hId hB
    thave hRel : (⌜ pc h = InitiatorLockAction ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) + 4 = n ⌝ ∧ ⌜ currentcpu h = c ⌝) ↝ ⌜ ¬ actionlock c ⌝ by
      tapply tlr_mono hB2
      tsplit_ands
      · tclear * - hAL hMatch hPLU
        tmonotone
        unveil_temporal
        grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    thave hS : □ ((⌜ pc h = InitiatorLockAction ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) + 4 = n ⌝ ∧ ⌜ currentcpu h = c ⌝) ∧ ⟨ NextStep ⟩ → ◯ (⌜ pc h = InitiatorLockAction ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) + 4 = n ⌝ ∧ ⌜ currentcpu h = c ⌝) ∨ ◯ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m) ∨ (((pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt) ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (6 * (List.countP (todo h) l) + (if pc h = InitiatorCheckCpuPmap then 5 else if pc h = InitiatorLockAction then 4 else if pc h = InitiatorSetActionNeeded then 3 else if pc h = InitiatorUnlockAction then 2 else if pc h = InitiatorInterrupt then 1 else 0)) < n) ⌝) by
      tclear * -
      tmonotone
      unveil_temporal_wp
      all_goals first
      | (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])
      | (intro hpc htd; by_cases hph : p = h; (subst hph; have hlt := tdrop_lt l cpu _ (by grind) htd; (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])); (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le]))
    thave hU := tlr_unless hNext hS hRel
    thave hFh := hFair h
    trcases hFh with ⟨hWh, -, -, -⟩
    thave hS2 : □ (((⌜ pc h = InitiatorLockAction ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) + 4 = n ⌝ ∧ ⌜ currentcpu h = c ⌝) ∧ ⌜ ¬ actionlock c ⌝) ∧ ⟨ NextStep ⟩ → ◯ ((⌜ pc h = InitiatorLockAction ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) + 4 = n ⌝ ∧ ⌜ currentcpu h = c ⌝) ∧ ⌜ ¬ actionlock c ⌝) ∨ ◯ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m) ∨ (((pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt) ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (6 * (List.countP (todo h) l) + (if pc h = InitiatorCheckCpuPmap then 5 else if pc h = InitiatorLockAction then 4 else if pc h = InitiatorSetActionNeeded then 3 else if pc h = InitiatorUnlockAction then 2 else if pc h = InitiatorInterrupt then 1 else 0)) < n) ⌝) by
      tclear * - hAL hMatch hPLU hPL
      tmonotone
      unveil_temporal_wp
      all_goals first
      | (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])
      | (intro hpc htd; by_cases hph : p = h; (subst hph; have hlt := tdrop_lt l cpu _ (by grind) htd; (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])); (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le]))
    thave hF3 : ((⌜ pc h = InitiatorLockAction ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l) ∧ 6 * (List.countP (todo h) l) + 4 = n ⌝ ∧ ⌜ currentcpu h = c ⌝) ∧ ⌜ ¬ actionlock c ⌝) ↝ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m) ∨ (((pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt) ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (6 * (List.countP (todo h) l) + (if pc h = InitiatorCheckCpuPmap then 5 else if pc h = InitiatorLockAction then 4 else if pc h = InitiatorSetActionNeeded then 3 else if pc h = InitiatorUnlockAction then 2 else if pc h = InitiatorInterrupt then 1 else 0)) < n) ⌝ by
      tapply tlr_wf1 hNext hWh hS2
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal_wp
        all_goals first
      | (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])
      | (intro hpc htd; have hlt := tdrop_lt l w _ (by grind) htd; (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le]))
      · tclear * -
        tmonotone
        unveil_temporal
        grind
    thave hQQ : ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m) ∨ (((pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt) ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (6 * (List.countP (todo h) l) + (if pc h = InitiatorCheckCpuPmap then 5 else if pc h = InitiatorLockAction then 4 else if pc h = InitiatorSetActionNeeded then 3 else if pc h = InitiatorUnlockAction then 2 else if pc h = InitiatorInterrupt then 1 else 0)) < n) ⌝ ↝ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m) ∨ (((pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt) ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (6 * (List.countP (todo h) l) + (if pc h = InitiatorCheckCpuPmap then 5 else if pc h = InitiatorLockAction then 4 else if pc h = InitiatorSetActionNeeded then 3 else if pc h = InitiatorUnlockAction then 2 else if pc h = InitiatorInterrupt then 1 else 0)) < n) ⌝ by
      tapply tlr_of_imp
      tclear * -
      tmonotone
      tintro x
      tassumption
    thave hOr := tlr_or hQQ hF3
    tapply tlr_trans hU hOr
  tapply tlr_val hC

veil_temporal_lemma lLoop (h : processor) (m : pmap) (l : List processor) :
    (□ ⟨NextStep⟩ ∧ fairL ∧ □ ⌜ ∀ c : processor, actionlock c ↔ ((pc c = ResponderRefreshTlb ∨ pc c = ResponderClearActionNeeded ∨ pc c = ResponderUnlockAction) ∨ ∃ q : processor, (pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction) ∧ currentcpu q = c) ⌝ ∧ □ ⌜ ∀ q : processor, (pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) → userpmap (currentcpu q) = writepmap q ⌝ ∧ □ ⌜ ∀ p q : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) → (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt ∨ pc q = InitiatorWaitForQuiescence ∨ pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb ∨ pc q = InitiatorUnlockPmap) → writepmap p = writepmap q → p = q ⌝ ∧ □ ⌜ ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m ⌝) |-tl- (⌜ ((pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt) ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ⌝ ↝ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m) ⌝) := by
  tstart hNext hFair hAL hMatch hPLU hPL
  thave hR : ∀ n : Nat, (⌜ ((pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt) ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (6 * (List.countP (todo h) l) + (if pc h = InitiatorCheckCpuPmap then 5 else if pc h = InitiatorLockAction then 4 else if pc h = InitiatorSetActionNeeded then 3 else if pc h = InitiatorUnlockAction then 2 else if pc h = InitiatorInterrupt then 1 else 0)) = n ⌝ ↝ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m) ∨ (((pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt) ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (6 * (List.countP (todo h) l) + (if pc h = InitiatorCheckCpuPmap then 5 else if pc h = InitiatorLockAction then 4 else if pc h = InitiatorSetActionNeeded then 3 else if pc h = InitiatorUnlockAction then 2 else if pc h = InitiatorInterrupt then 1 else 0)) < n) ⌝) by
    tintro n
    thave_veil_temporal_lemma h1 := lForSend h m l n ⟨hNext, hFair⟩
    thave_veil_temporal_lemma h2 := lCheck h m l n ⟨hNext, hFair⟩
    thave_veil_temporal_lemma h3 := lLockAction h m l n ⟨hNext, hFair, hAL, hMatch, hPLU, hPL⟩
    thave_veil_temporal_lemma h4 := lSetAN h m l n ⟨hNext, hFair⟩
    thave_veil_temporal_lemma h5 := lUnlockA h m l n ⟨hNext, hFair⟩
    thave_veil_temporal_lemma h6 := lInterrupt h m l n ⟨hNext, hFair⟩
    thave h56 := tlr_or h5 h6
    thave h46 := tlr_or h4 h56
    thave h36 := tlr_or h3 h46
    thave h26 := tlr_or h2 h36
    thave h16 := tlr_or h1 h26
    tapply tlr_mono h16
    tsplit_ands
    · tclear * -
      tmonotone
      unveil_temporal
      grind (splits := 40)
    · tclear * -
      tmonotone
      tintro x
      tassumption
  tapply tlr_wfr hR
end

-- lemma module TLRank
section
def rkc {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] (x : pcLabel) : Nat :=
  if x = pcLabel_EnumClass.MainCheck then 7
  else if x = pcLabel_EnumClass.MainChoose then 6
  else if x = pcLabel_EnumClass.InitiatorDeactivate then 5
  else if x = pcLabel_EnumClass.MainHandleInterrupt then 3
  else if x = pcLabel_EnumClass.ResponderReactivate then 3
  else if x = pcLabel_EnumClass.ResponderCheck then 2
  else if x = pcLabel_EnumClass.ResponderDeactivate then 1
  else if x = pcLabel_EnumClass.ResponderLockAction then 0
  else 4

theorem rkc_Boot {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.Boot : pcLabel) = 4 := by
  unfold rkc
  grind

theorem rkc_MainCheck {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.MainCheck : pcLabel) = 7 := by
  unfold rkc
  grind

theorem rkc_MainChoose {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.MainChoose : pcLabel) = 6 := by
  unfold rkc
  grind

theorem rkc_MainHandleInterrupt {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.MainHandleInterrupt : pcLabel) = 3 := by
  unfold rkc
  grind

theorem rkc_InitiatorDeactivate {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.InitiatorDeactivate : pcLabel) = 5 := by
  unfold rkc
  grind

theorem rkc_InitiatorLockPmap {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.InitiatorLockPmap : pcLabel) = 4 := by
  unfold rkc
  grind

theorem rkc_InitiatorForSend {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.InitiatorForSend : pcLabel) = 4 := by
  unfold rkc
  grind

theorem rkc_InitiatorCheckCpuPmap {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.InitiatorCheckCpuPmap : pcLabel) = 4 := by
  unfold rkc
  grind

theorem rkc_InitiatorLockAction {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.InitiatorLockAction : pcLabel) = 4 := by
  unfold rkc
  grind

theorem rkc_InitiatorSetActionNeeded {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.InitiatorSetActionNeeded : pcLabel) = 4 := by
  unfold rkc
  grind

theorem rkc_InitiatorUnlockAction {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.InitiatorUnlockAction : pcLabel) = 4 := by
  unfold rkc
  grind

theorem rkc_InitiatorInterrupt {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.InitiatorInterrupt : pcLabel) = 4 := by
  unfold rkc
  grind

theorem rkc_InitiatorWaitForQuiescence {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.InitiatorWaitForQuiescence : pcLabel) = 4 := by
  unfold rkc
  grind

theorem rkc_InitiatorUpdateEntry {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.InitiatorUpdateEntry : pcLabel) = 4 := by
  unfold rkc
  grind

theorem rkc_InitiatorMaybeRefreshOwnTlb {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.InitiatorMaybeRefreshOwnTlb : pcLabel) = 4 := by
  unfold rkc
  grind

theorem rkc_InitiatorUnlockPmap {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.InitiatorUnlockPmap : pcLabel) = 4 := by
  unfold rkc
  grind

theorem rkc_InitiatorReactivate {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.InitiatorReactivate : pcLabel) = 4 := by
  unfold rkc
  grind

theorem rkc_ResponderCheck {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.ResponderCheck : pcLabel) = 2 := by
  unfold rkc
  grind

theorem rkc_ResponderDeactivate {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.ResponderDeactivate : pcLabel) = 1 := by
  unfold rkc
  grind

theorem rkc_ResponderLockAction {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.ResponderLockAction : pcLabel) = 0 := by
  unfold rkc
  grind

theorem rkc_ResponderRefreshTlb {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.ResponderRefreshTlb : pcLabel) = 4 := by
  unfold rkc
  grind

theorem rkc_ResponderClearActionNeeded {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.ResponderClearActionNeeded : pcLabel) = 4 := by
  unfold rkc
  grind

theorem rkc_ResponderUnlockAction {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.ResponderUnlockAction : pcLabel) = 4 := by
  unfold rkc
  grind

theorem rkc_ResponderReactivate {pcLabel : Type} [DecidableEq pcLabel] [pcLabel_EnumClass pcLabel] : rkc (pcLabel_EnumClass.ResponderReactivate : pcLabel) = 3 := by
  unfold rkc
  grind
end

-- lemma module TLWfq
section
veil_temporal_def fairW := ∀ p, (𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p ∨ ReactivateResponder p) ∧
    𝒮ℱ (BootProcessor p) ∧ 𝒮ℱ (AcquirePmapLock p) ∧ 𝒮ℱ (AcquireResponderActionLock p))

veil_temporal_lemma wEmpty (h : processor) (m : pmap) (l : List processor) (n : Nat) :
    (□ ⟨NextStep⟩ ∧ fairW) |-tl- (⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (List.countP (todo h) l) = n ∧ (∀ C, ¬ todo h C) ⌝ ↝ ⌜ (pc h = InitiatorUpdateEntry ∧ writepmap h = m) ∨ ((pc h = InitiatorWaitForQuiescence ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (List.countP (todo h) l) < n) ⌝) := by
  tstart hNext hFair
  tunfold fairW at hFair
  tspecialize hFair h
  trcases hFair with ⟨hW, -, -, -⟩
  thave h1 : □ (⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (List.countP (todo h) l) = n ∧ (∀ C, ¬ todo h C) ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (List.countP (todo h) l) = n ∧ (∀ C, ¬ todo h C) ⌝ ∨ ◯ ⌜ (pc h = InitiatorUpdateEntry ∧ writepmap h = m) ∨ ((pc h = InitiatorWaitForQuiescence ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (List.countP (todo h) l) < n) ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])
  tapply tlr_wf1 hNext hW h1
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])
  · tclear * -
    tmonotone
    unveil_temporal
    grind

set_option maxHeartbeats 4000000 in
veil_temporal_lemma wPer (h : processor) (m : pmap) (l : List processor) (n : Nat) (c : processor) :
    (□ ⟨NextStep⟩ ∧ fairW ∧ □ ⌜ ∀ q c : processor, todo q c → pc c ≠ Boot ⌝ ∧ □ ⌜ ∀ p : processor, active p ↔ ¬ (pc p = InitiatorLockPmap ∨ pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap ∨ pc p = InitiatorReactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction ∨ pc p = ResponderReactivate) ⌝ ∧ □ ⌜ ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → actionneeded p ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → ¬ (pc p = Boot ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction) ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → (interrupt p ∨ (pc p = ResponderCheck ∨ pc p = ResponderDeactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderReactivate)) ⌝) |-tl- (□ (□ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (List.countP (todo h) l) = n ∧ todo h c ⌝ → ◇ □ Enabled (BootProcessor h · ∨ MainCheckTlb h ∨ ChooseInitiator h ∨ SkipInitiator h ∨ HandleInterrupt h ∨ BeginShootdown h · ∨ AcquirePmapLock h ∨ SelectShootdownCpu h · ∨ ExitShootdownCpuLoop h ∨ CheckCpuPmap h ∨ AcquireActionLockForCpu h ∨ SetActionNeeded h ∨ UnlockActionForCpu h ∨ InterruptCpu h ∨ WaitForCpuQuiescence h · ∨ ExitQuiescenceLoop h ∨ UpdatePageEntry h · ∨ MaybeRefreshOwnTlb h ∨ UnlockPmap h ∨ ReactivateInitiator h ∨ CheckActionNeeded h ∨ DeactivateResponder h ∨ AcquireResponderActionLock h ∨ RefreshTlbFromPmap h ∨ ClearActionNeeded h ∨ UnlockResponderAction h ∨ ReactivateResponder h))) := by
  tstart hNext hFair hTodo hAct hPL hN2 hPC2 hW2
  tunfold fairW at hFair
  thave hFc := hFair c
  trcases hFc with ⟨hWc, -, -, -⟩
  tclear hFair
  thave hEnC : □ (Enabled (BootProcessor c · ∨ MainCheckTlb c ∨ ChooseInitiator c ∨ SkipInitiator c ∨ HandleInterrupt c ∨ BeginShootdown c · ∨ AcquirePmapLock c ∨ SelectShootdownCpu c · ∨ ExitShootdownCpuLoop c ∨ CheckCpuPmap c ∨ AcquireActionLockForCpu c ∨ SetActionNeeded c ∨ UnlockActionForCpu c ∨ InterruptCpu c ∨ WaitForCpuQuiescence c · ∨ ExitQuiescenceLoop c ∨ UpdatePageEntry c · ∨ MaybeRefreshOwnTlb c ∨ UnlockPmap c ∨ ReactivateInitiator c ∨ CheckActionNeeded c ∨ DeactivateResponder c ∨ AcquireResponderActionLock c ∨ RefreshTlbFromPmap c ∨ ClearActionNeeded c ∨ UnlockResponderAction c ∨ ReactivateResponder c) ∨ ¬ ⌜ c ≠ h ∧ userpmap c = writepmap h ∧ (pc c = MainCheck ∨ pc c = MainChoose ∨ pc c = MainHandleInterrupt ∨ pc c = InitiatorDeactivate ∨ pc c = ResponderCheck ∨ pc c = ResponderDeactivate) ⌝) by
    tclear * -
    tmonotone
    unveil_temporal
    grind
  thave hDec : ∀ k : Nat, □ (⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (List.countP (todo h) l) = n ∧ todo h c ⌝ ∧ ⌜ (if c = h ∨ userpmap c ≠ writepmap h then 0 else rkc (pc c)) = k ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ (if c = h ∨ userpmap c ≠ writepmap h then 0 else rkc (pc c)) ≤ k ⌝) by
    tintro k
    tclear * - hTodo hAct hPL hN2 hPC2 hW2
    tmonotone
    unveil_temporal_wp
    all_goals grind [rkc_Boot, rkc_MainCheck, rkc_MainChoose, rkc_MainHandleInterrupt, rkc_InitiatorDeactivate, rkc_InitiatorLockPmap, rkc_InitiatorForSend, rkc_InitiatorCheckCpuPmap, rkc_InitiatorLockAction, rkc_InitiatorSetActionNeeded, rkc_InitiatorUnlockAction, rkc_InitiatorInterrupt, rkc_InitiatorWaitForQuiescence, rkc_InitiatorUpdateEntry, rkc_InitiatorMaybeRefreshOwnTlb, rkc_InitiatorUnlockPmap, rkc_InitiatorReactivate, rkc_ResponderCheck, rkc_ResponderDeactivate, rkc_ResponderLockAction, rkc_ResponderRefreshTlb, rkc_ResponderClearActionNeeded, rkc_ResponderUnlockAction, rkc_ResponderReactivate]
  tapply tlr_pean hNext hWc hEnC hDec
  tsplit_ands
  · tintro k
    tclear * - hTodo hAct hPL hN2 hPC2 hW2
    tmonotone
    unveil_temporal_wp
    all_goals grind [rkc_Boot, rkc_MainCheck, rkc_MainChoose, rkc_MainHandleInterrupt, rkc_InitiatorDeactivate, rkc_InitiatorLockPmap, rkc_InitiatorForSend, rkc_InitiatorCheckCpuPmap, rkc_InitiatorLockAction, rkc_InitiatorSetActionNeeded, rkc_InitiatorUnlockAction, rkc_InitiatorInterrupt, rkc_InitiatorWaitForQuiescence, rkc_InitiatorUpdateEntry, rkc_InitiatorMaybeRefreshOwnTlb, rkc_InitiatorUnlockPmap, rkc_InitiatorReactivate, rkc_ResponderCheck, rkc_ResponderDeactivate, rkc_ResponderLockAction, rkc_ResponderRefreshTlb, rkc_ResponderClearActionNeeded, rkc_ResponderUnlockAction, rkc_ResponderReactivate]
  · tintro k
    tclear * - hTodo hAct hPL hN2 hPC2 hW2
    tmonotone
    unveil_temporal_wp
    all_goals grind [rkc_Boot, rkc_MainCheck, rkc_MainChoose, rkc_MainHandleInterrupt, rkc_InitiatorDeactivate, rkc_InitiatorLockPmap, rkc_InitiatorForSend, rkc_InitiatorCheckCpuPmap, rkc_InitiatorLockAction, rkc_InitiatorSetActionNeeded, rkc_InitiatorUnlockAction, rkc_InitiatorInterrupt, rkc_InitiatorWaitForQuiescence, rkc_InitiatorUpdateEntry, rkc_InitiatorMaybeRefreshOwnTlb, rkc_InitiatorUnlockPmap, rkc_InitiatorReactivate, rkc_ResponderCheck, rkc_ResponderDeactivate, rkc_ResponderLockAction, rkc_ResponderRefreshTlb, rkc_ResponderClearActionNeeded, rkc_ResponderUnlockAction, rkc_ResponderReactivate]
  · tclear * - hTodo hAct hPL hN2 hPC2 hW2
    tmonotone
    unveil_temporal
    have := pcLabel_EnumClass.complete (s.pc c)
    grind

veil_temporal_lemma wNonEmpty (h : processor) (m : pmap) (l : List processor) (n : Nat) (c : processor) :
    (□ ⟨NextStep⟩ ∧ fairW ∧ □ ⌜ ∀ q c : processor, todo q c → pc c ≠ Boot ⌝ ∧ □ ⌜ ∀ p : processor, active p ↔ ¬ (pc p = InitiatorLockPmap ∨ pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap ∨ pc p = InitiatorReactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction ∨ pc p = ResponderReactivate) ⌝ ∧ □ ⌜ ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → actionneeded p ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → ¬ (pc p = Boot ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction) ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → (interrupt p ∨ (pc p = ResponderCheck ∨ pc p = ResponderDeactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderReactivate)) ⌝) |-tl- (⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (List.countP (todo h) l) = n ∧ todo h c ⌝ ↝ ⌜ (pc h = InitiatorUpdateEntry ∧ writepmap h = m) ∨ ((pc h = InitiatorWaitForQuiescence ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (List.countP (todo h) l) < n) ⌝) := by
  tstart hNext hFair hTodo hAct hPL hN2 hPC2 hW2
  thave_veil_temporal_lemma hPer := wPer h m l n c ⟨hNext, hFair, hTodo, hAct, hPL, hN2, hPC2, hW2⟩
  tunfold fairW at hFair
  thave hFh := hFair h
  trcases hFh with ⟨hWh, -, -, -⟩
  tclear hFair
  thave h1 : □ (⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (List.countP (todo h) l) = n ∧ todo h c ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (List.countP (todo h) l) = n ∧ todo h c ⌝ ∨ ◯ ⌜ (pc h = InitiatorUpdateEntry ∧ writepmap h = m) ∨ ((pc h = InitiatorWaitForQuiescence ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (List.countP (todo h) l) < n) ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals first
      | (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])
      | (intro hpc htd hcond; by_cases hph : p = h; (subst hph; have hlt := tdrop_lt l cpu _ (by grind) htd; (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])); (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le]))
  tapply tlr_wf1p hNext hWh h1
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals first
      | (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le])
      | (intro hpc htd hcond; have hlt := tdrop_lt l w _ (by grind) htd; (simp -failIfUnchanged only [cnt_ite, cnt_sel, cnt_fold]; grind [tdrop_lt, tdrop_le]))
  · tassumption

veil_temporal_lemma wWfq (h : processor) (m : pmap) (l : List processor) :
    (□ ⟨NextStep⟩ ∧ fairW ∧ □ ⌜ ∀ q c : processor, todo q c → pc c ≠ Boot ⌝ ∧ □ ⌜ ∀ p : processor, active p ↔ ¬ (pc p = InitiatorLockPmap ∨ pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap ∨ pc p = InitiatorReactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction ∨ pc p = ResponderReactivate) ⌝ ∧ □ ⌜ ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → actionneeded p ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → ¬ (pc p = Boot ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction) ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → (interrupt p ∨ (pc p = ResponderCheck ∨ pc p = ResponderDeactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderReactivate)) ⌝) |-tl- (⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ⌝ ↝ ⌜ (pc h = InitiatorUpdateEntry ∧ writepmap h = m) ⌝) := by
  tstart hNext hFair hTodo hAct hPL hN2 hPC2 hW2
  thave hR : ∀ n : Nat, (⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (List.countP (todo h) l) = n ⌝ ↝ ⌜ (pc h = InitiatorUpdateEntry ∧ writepmap h = m) ∨ ((pc h = InitiatorWaitForQuiescence ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (List.countP (todo h) l) < n) ⌝) by
    tintro n
    thave_veil_temporal_lemma hE := wEmpty h m l n ⟨hNext, hFair⟩
    thave hNE : ∀ c : processor, (⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (List.countP (todo h) l) = n ∧ todo h c ⌝ ↝ ⌜ (pc h = InitiatorUpdateEntry ∧ writepmap h = m) ∨ ((pc h = InitiatorWaitForQuiescence ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ∧ (List.countP (todo h) l) < n) ⌝) by
      tintro c
      thave_veil_temporal_lemma hc := wNonEmpty h m l n c ⟨hNext, hFair, hTodo, hAct, hPL, hN2, hPC2, hW2⟩
      tassumption
    thave hEx := tlr_exists hNE
    thave hOr := tlr_or hE hEx
    tapply tlr_mono hOr
    tsplit_ands
    · tclear * -
      tmonotone
      unveil_temporal
      grind
    · tclear * -
      tmonotone
      tintro x
      tassumption
  tapply tlr_wfr hR
end

-- lemma module TLHold
section
veil_temporal_def fairH := ∀ p, (𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p ∨ ReactivateResponder p) ∧
    𝒮ℱ (BootProcessor p) ∧ 𝒮ℱ (AcquirePmapLock p) ∧ 𝒮ℱ (AcquireResponderActionLock p))

veil_temporal_lemma hHolder (h : processor) (m : pmap) :
    (□ ⟨NextStep⟩ ∧ fairH ∧ □ ⌜ ∃ l : List processor, ∀ c, ¬ pc c = Boot → c ∈ l ⌝ ∧ □ ⌜ ∀ c : processor, actionlock c ↔ ((pc c = ResponderRefreshTlb ∨ pc c = ResponderClearActionNeeded ∨ pc c = ResponderUnlockAction) ∨ ∃ q : processor, (pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction) ∧ currentcpu q = c) ⌝ ∧ □ ⌜ ∀ q : processor, (pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) → userpmap (currentcpu q) = writepmap q ⌝ ∧ □ ⌜ ∀ p q : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) → (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt ∨ pc q = InitiatorWaitForQuiescence ∨ pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb ∨ pc q = InitiatorUnlockPmap) → writepmap p = writepmap q → p = q ⌝ ∧ □ ⌜ ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m ⌝ ∧ □ ⌜ ∀ q c : processor, todo q c → pc c ≠ Boot ⌝ ∧ □ ⌜ ∀ p : processor, active p ↔ ¬ (pc p = InitiatorLockPmap ∨ pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap ∨ pc p = InitiatorReactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction ∨ pc p = ResponderReactivate) ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → actionneeded p ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → ¬ (pc p = Boot ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction) ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → (interrupt p ∨ (pc p = ResponderCheck ∨ pc p = ResponderDeactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderReactivate)) ⌝) |-tl- (⌜ (pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt ∨ pc h = InitiatorWaitForQuiescence ∨ pc h = InitiatorUpdateEntry ∨ pc h = InitiatorMaybeRefreshOwnTlb ∨ pc h = InitiatorUnlockPmap) ∧ writepmap h = m ⌝ ↝ ⌜ pc h = InitiatorReactivate ∧ ¬ plock m ⌝) := by
  tstart hNext hFair hFin hAL hMatch hPLU hPL hTodo hAct hN2 hPC2 hW2
  thave hLl : ∀ l : List processor, (⌜ ((pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt) ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ⌝ ↝ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m) ⌝) by
    tintro l
    thave_veil_temporal_lemma x := lLoop h m l ⟨hNext, hFair, hAL, hMatch, hPLU, hPL⟩
    tassumption
  thave hLe := tlr_exists hLl
  thave hL : ⌜ (pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt) ∧ writepmap h = m ⌝ ↝ ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m) ⌝ by
    tapply tlr_mono hLe
    tsplit_ands
    · tclear * - hFin hTodo
      tmonotone
      unveil_temporal
      obtain ⟨l, hl⟩ := ‹∃ l : List processor, _›
      exact ⟨l, by grind⟩
    · tclear * -
      tmonotone
      tintro x
      tassumption
  thave hWl : ∀ l : List processor, (⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m ∧ (∀ c, todo h c → c ∈ l)) ⌝ ↝ ⌜ (pc h = InitiatorUpdateEntry ∧ writepmap h = m) ⌝) by
    tintro l
    thave_veil_temporal_lemma x := wWfq h m l ⟨hNext, hFair, hTodo, hAct, hPL, hN2, hPC2, hW2⟩
    tassumption
  thave hWe := tlr_exists hWl
  thave hW : ⌜ (pc h = InitiatorWaitForQuiescence ∧ writepmap h = m) ⌝ ↝ ⌜ (pc h = InitiatorUpdateEntry ∧ writepmap h = m) ⌝ by
    tapply tlr_mono hWe
    tsplit_ands
    · tclear * - hFin hTodo
      tmonotone
      unveil_temporal
      obtain ⟨l, hl⟩ := ‹∃ l : List processor, _›
      exact ⟨l, by grind⟩
    · tclear * -
      tmonotone
      tintro x
      tassumption
  thave_veil_temporal_lemma hU := bUpd h m ⟨hNext, hFair⟩
  thave_veil_temporal_lemma hMb := bMaybe h m ⟨hNext, hFair⟩
  thave_veil_temporal_lemma hUP := bUnlockP h m ⟨hNext, hFair⟩
  thave hMR := tlr_trans hMb hUP
  thave hUE := tlr_trans hU hMR
  thave hWQ := tlr_trans hW hUE
  thave hLP := tlr_trans hL hWQ
  thave o1 := tlr_or hMR hUP
  thave o2 := tlr_or hUE o1
  thave o3 := tlr_or hWQ o2
  thave o4 := tlr_or hLP o3
  tapply tlr_mono o4
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal
    grind
  · tclear * -
    tmonotone
    tintro x
    tassumption

veil_temporal_lemma lockRelease (m : pmap) :
    (□ ⟨NextStep⟩ ∧ fairH ∧ □ ⌜ ∃ l : List processor, ∀ c, ¬ pc c = Boot → c ∈ l ⌝ ∧ □ ⌜ ∀ c : processor, actionlock c ↔ ((pc c = ResponderRefreshTlb ∨ pc c = ResponderClearActionNeeded ∨ pc c = ResponderUnlockAction) ∨ ∃ q : processor, (pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction) ∧ currentcpu q = c) ⌝ ∧ □ ⌜ ∀ q : processor, (pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) → userpmap (currentcpu q) = writepmap q ⌝ ∧ □ ⌜ ∀ p q : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) → (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt ∨ pc q = InitiatorWaitForQuiescence ∨ pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb ∨ pc q = InitiatorUnlockPmap) → writepmap p = writepmap q → p = q ⌝ ∧ □ ⌜ ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m ⌝ ∧ □ ⌜ ∀ q c : processor, todo q c → pc c ≠ Boot ⌝ ∧ □ ⌜ ∀ p : processor, active p ↔ ¬ (pc p = InitiatorLockPmap ∨ pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap ∨ pc p = InitiatorReactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction ∨ pc p = ResponderReactivate) ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → actionneeded p ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → ¬ (pc p = Boot ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction) ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → (interrupt p ∨ (pc p = ResponderCheck ∨ pc p = ResponderDeactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderReactivate)) ⌝) |-tl- (⌜ plock m ⌝ ↝ ⌜ ¬ plock m ⌝) := by
  tstart hNext hFair hFin hAL hMatch hPLU hPL hTodo hAct hN2 hPC2 hW2
  thave hH : ∀ h : processor, (⌜ (pc h = InitiatorForSend ∨ pc h = InitiatorCheckCpuPmap ∨ pc h = InitiatorLockAction ∨ pc h = InitiatorSetActionNeeded ∨ pc h = InitiatorUnlockAction ∨ pc h = InitiatorInterrupt ∨ pc h = InitiatorWaitForQuiescence ∨ pc h = InitiatorUpdateEntry ∨ pc h = InitiatorMaybeRefreshOwnTlb ∨ pc h = InitiatorUnlockPmap) ∧ writepmap h = m ⌝ ↝ ⌜ ¬ plock m ⌝) by
    tintro h
    thave_veil_temporal_lemma x := hHolder h m ⟨hNext, hFair, hFin, hAL, hMatch, hPLU, hPL, hTodo, hAct, hN2, hPC2, hW2⟩
    tapply tlr_mono x
    tsplit_ands
    · tclear * -
      tmonotone
      tintro y
      tassumption
    · tclear * -
      tmonotone
      unveil_temporal
      grind
  thave hE := tlr_exists hH
  tapply tlr_mono hE
  tsplit_ands
  · tclear * - hPL
    tmonotone
    unveil_temporal
    grind
  · tclear * -
    tmonotone
    tintro y
    tassumption
end

-- lemma module TLMain
section
veil_temporal_def fairM := ∀ p, (𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p ∨ ReactivateResponder p) ∧
    𝒮ℱ (BootProcessor p) ∧ 𝒮ℱ (AcquirePmapLock p) ∧ 𝒮ℱ (AcquireResponderActionLock p))

veil_temporal_lemma mBoot (p : processor) :
    (□ ⟨NextStep⟩ ∧ fairM ∧ □ ⌜ ∃ l : List processor, ∀ c, ¬ pc c = Boot → c ∈ l ⌝ ∧ □ ⌜ ∀ c : processor, actionlock c ↔ ((pc c = ResponderRefreshTlb ∨ pc c = ResponderClearActionNeeded ∨ pc c = ResponderUnlockAction) ∨ ∃ q : processor, (pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction) ∧ currentcpu q = c) ⌝ ∧ □ ⌜ ∀ q : processor, (pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) → userpmap (currentcpu q) = writepmap q ⌝ ∧ □ ⌜ ∀ p q : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) → (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt ∨ pc q = InitiatorWaitForQuiescence ∨ pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb ∨ pc q = InitiatorUnlockPmap) → writepmap p = writepmap q → p = q ⌝ ∧ □ ⌜ ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m ⌝ ∧ □ ⌜ ∀ q c : processor, todo q c → pc c ≠ Boot ⌝ ∧ □ ⌜ ∀ p : processor, active p ↔ ¬ (pc p = InitiatorLockPmap ∨ pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap ∨ pc p = InitiatorReactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction ∨ pc p = ResponderReactivate) ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → actionneeded p ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → ¬ (pc p = Boot ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction) ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → (interrupt p ∨ (pc p = ResponderCheck ∨ pc p = ResponderDeactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderReactivate)) ⌝) |-tl- (⌜ pc p = Boot ⌝ ↝ ⌜ pc p = MainCheck ⌝) := by
  tstart hNext hFair hFin hAL hMatch hPLU hPL hTodo hAct hN2 hPC2 hW2
  thave_veil_temporal_lemma hL := lockRelease default ⟨hNext, hFair, hFin, hAL, hMatch, hPLU, hPL, hTodo, hAct, hN2, hPC2, hW2⟩
  tunfold fairM at hFair
  thave hFp := hFair p
  trcases hFp with ⟨-, hSF, -, -⟩
  thave hS : □ (⌜ pc p = Boot ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc p = Boot ⌝ ∨ ◯ ⌜ pc p = MainCheck ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  thave hId : ⌜ ¬ plock default ⌝ ↝ ⌜ ¬ plock default ⌝ by
    tapply tlr_of_imp
    tclear * -
    tmonotone
    tintro x
    tassumption
  thave hOr := tlr_or hL hId
  thave hR : ⌜ pc p = Boot ⌝ ↝ ⌜ ¬ plock default ⌝ by
    tapply tlr_mono hOr
    tsplit_ands
    · tclear * -
      tmonotone
      unveil_temporal
      grind
    · tclear * -
      tmonotone
      tintro x
      tassumption
  thave hU := tlr_unless hNext hS hR
  tapply tlr_sf1 hNext hSF hS
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  · tapply tlr_mono hU
    tsplit_ands
    · tclear * -
      tmonotone
      tintro x
      tassumption
    · tclear * -
      tmonotone
      unveil_temporal
      grind

veil_temporal_lemma mLockPmap (p : processor) (m : pmap) :
    (□ ⟨NextStep⟩ ∧ fairM ∧ □ ⌜ ∃ l : List processor, ∀ c, ¬ pc c = Boot → c ∈ l ⌝ ∧ □ ⌜ ∀ c : processor, actionlock c ↔ ((pc c = ResponderRefreshTlb ∨ pc c = ResponderClearActionNeeded ∨ pc c = ResponderUnlockAction) ∨ ∃ q : processor, (pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction) ∧ currentcpu q = c) ⌝ ∧ □ ⌜ ∀ q : processor, (pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) → userpmap (currentcpu q) = writepmap q ⌝ ∧ □ ⌜ ∀ p q : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) → (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt ∨ pc q = InitiatorWaitForQuiescence ∨ pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb ∨ pc q = InitiatorUnlockPmap) → writepmap p = writepmap q → p = q ⌝ ∧ □ ⌜ ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m ⌝ ∧ □ ⌜ ∀ q c : processor, todo q c → pc c ≠ Boot ⌝ ∧ □ ⌜ ∀ p : processor, active p ↔ ¬ (pc p = InitiatorLockPmap ∨ pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap ∨ pc p = InitiatorReactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction ∨ pc p = ResponderReactivate) ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → actionneeded p ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → ¬ (pc p = Boot ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction) ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → (interrupt p ∨ (pc p = ResponderCheck ∨ pc p = ResponderDeactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderReactivate)) ⌝) |-tl- (⌜ pc p = InitiatorLockPmap ∧ writepmap p = m ⌝ ↝ ⌜ pc p = InitiatorForSend ∧ writepmap p = m ⌝) := by
  tstart hNext hFair hFin hAL hMatch hPLU hPL hTodo hAct hN2 hPC2 hW2
  thave_veil_temporal_lemma hL := lockRelease m ⟨hNext, hFair, hFin, hAL, hMatch, hPLU, hPL, hTodo, hAct, hN2, hPC2, hW2⟩
  tunfold fairM at hFair
  thave hFp := hFair p
  trcases hFp with ⟨-, -, hSF, -⟩
  thave hS : □ (⌜ pc p = InitiatorLockPmap ∧ writepmap p = m ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc p = InitiatorLockPmap ∧ writepmap p = m ⌝ ∨ ◯ ⌜ pc p = InitiatorForSend ∧ writepmap p = m ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  thave hId : ⌜ ¬ plock m ⌝ ↝ ⌜ ¬ plock m ⌝ by
    tapply tlr_of_imp
    tclear * -
    tmonotone
    tintro x
    tassumption
  thave hOr := tlr_or hL hId
  thave hR : ⌜ pc p = InitiatorLockPmap ∧ writepmap p = m ⌝ ↝ ⌜ ¬ plock m ⌝ by
    tapply tlr_mono hOr
    tsplit_ands
    · tclear * -
      tmonotone
      unveil_temporal
      grind
    · tclear * -
      tmonotone
      tintro x
      tassumption
  thave hU := tlr_unless hNext hS hR
  tapply tlr_sf1 hNext hSF hS
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  · tapply tlr_mono hU
    tsplit_ands
    · tclear * -
      tmonotone
      tintro x
      tassumption
    · tclear * -
      tmonotone
      unveil_temporal
      grind

veil_temporal_lemma mRLock (p : processor) (m : pmap) :
    (□ ⟨NextStep⟩ ∧ fairM ∧ □ ⌜ ∃ l : List processor, ∀ c, ¬ pc c = Boot → c ∈ l ⌝ ∧ □ ⌜ ∀ c : processor, actionlock c ↔ ((pc c = ResponderRefreshTlb ∨ pc c = ResponderClearActionNeeded ∨ pc c = ResponderUnlockAction) ∨ ∃ q : processor, (pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction) ∧ currentcpu q = c) ⌝ ∧ □ ⌜ ∀ q : processor, (pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) → userpmap (currentcpu q) = writepmap q ⌝ ∧ □ ⌜ ∀ p q : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) → (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt ∨ pc q = InitiatorWaitForQuiescence ∨ pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb ∨ pc q = InitiatorUnlockPmap) → writepmap p = writepmap q → p = q ⌝ ∧ □ ⌜ ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m ⌝ ∧ □ ⌜ ∀ q c : processor, todo q c → pc c ≠ Boot ⌝ ∧ □ ⌜ ∀ p : processor, active p ↔ ¬ (pc p = InitiatorLockPmap ∨ pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap ∨ pc p = InitiatorReactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction ∨ pc p = ResponderReactivate) ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → actionneeded p ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → ¬ (pc p = Boot ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction) ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → (interrupt p ∨ (pc p = ResponderCheck ∨ pc p = ResponderDeactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderReactivate)) ⌝) |-tl- (⌜ pc p = ResponderLockAction ∧ userpmap p = m ⌝ ↝ ⌜ pc p = ResponderRefreshTlb ⌝) := by
  tstart hNext hFair hFin hAL hMatch hPLU hPL hTodo hAct hN2 hPC2 hW2
  thave_veil_temporal_lemma hL := lockRelease m ⟨hNext, hFair, hFin, hAL, hMatch, hPLU, hPL, hTodo, hAct, hN2, hPC2, hW2⟩
  tunfold fairM at hFair
  thave hFp := hFair p
  trcases hFp with ⟨-, -, -, hSF⟩
  thave hS : □ (⌜ pc p = ResponderLockAction ∧ userpmap p = m ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc p = ResponderLockAction ∧ userpmap p = m ⌝ ∨ ◯ ⌜ pc p = ResponderRefreshTlb ⌝) by
    tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  thave hId : ⌜ ¬ plock m ⌝ ↝ ⌜ ¬ plock m ⌝ by
    tapply tlr_of_imp
    tclear * -
    tmonotone
    tintro x
    tassumption
  thave hOr := tlr_or hL hId
  thave hR : ⌜ pc p = ResponderLockAction ∧ userpmap p = m ⌝ ↝ ⌜ ¬ plock m ⌝ by
    tapply tlr_mono hOr
    tsplit_ands
    · tclear * -
      tmonotone
      unveil_temporal
      grind
    · tclear * -
      tmonotone
      tintro x
      tassumption
  thave hU := tlr_unless hNext hS hR
  tapply tlr_sf1 hNext hSF hS
  tsplit_ands
  · tclear * -
    tmonotone
    unveil_temporal_wp
    all_goals grind
  · tapply tlr_mono hU
    tsplit_ands
    · tclear * -
      tmonotone
      tintro x
      tassumption
    · tclear * -
      tmonotone
      unveil_temporal
      grind
end

-- lemma module TLFinal
section
veil_temporal_def fairF := ∀ p, (𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p ∨ ReactivateResponder p) ∧
    𝒮ℱ (BootProcessor p) ∧ 𝒮ℱ (AcquirePmapLock p) ∧ 𝒮ℱ (AcquireResponderActionLock p))

set_option maxHeartbeats 8000000 in
veil_temporal_lemma mainProgress (p : processor) :
    (□ ⟨NextStep⟩ ∧ fairF ∧ □ ⌜ ∃ l : List processor, ∀ c, ¬ pc c = Boot → c ∈ l ⌝ ∧ □ ⌜ ∀ c : processor, actionlock c ↔ ((pc c = ResponderRefreshTlb ∨ pc c = ResponderClearActionNeeded ∨ pc c = ResponderUnlockAction) ∨ ∃ q : processor, (pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction) ∧ currentcpu q = c) ⌝ ∧ □ ⌜ ∀ q : processor, (pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) → userpmap (currentcpu q) = writepmap q ⌝ ∧ □ ⌜ ∀ p q : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) → (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt ∨ pc q = InitiatorWaitForQuiescence ∨ pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb ∨ pc q = InitiatorUnlockPmap) → writepmap p = writepmap q → p = q ⌝ ∧ □ ⌜ ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m ⌝ ∧ □ ⌜ ∀ q c : processor, todo q c → pc c ≠ Boot ⌝ ∧ □ ⌜ ∀ p : processor, active p ↔ ¬ (pc p = InitiatorLockPmap ∨ pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap ∨ pc p = InitiatorReactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction ∨ pc p = ResponderReactivate) ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → actionneeded p ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → ¬ (pc p = Boot ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction) ⌝ ∧ □ ⌜ ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → (interrupt p ∨ (pc p = ResponderCheck ∨ pc p = ResponderDeactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderReactivate)) ⌝) |-tl- (□ ◇ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝) := by
  tstart hNext hFair hFin hAL hMatch hPLU hPL hTodo hAct hN2 hPC2 hW2
  thave_veil_temporal_lemma sMC := bMainChoose p ⟨hNext, hFair⟩
  thave_veil_temporal_lemma sDe := bDeactivate p ⟨hNext, hFair⟩
  thave_veil_temporal_lemma sMHI := bMHI p ⟨hNext, hFair⟩
  thave_veil_temporal_lemma sRC := bRCheck p ⟨hNext, hFair⟩
  thave_veil_temporal_lemma sRD := bRDeact p ⟨hNext, hFair⟩
  thave_veil_temporal_lemma sRR := bRRefresh p ⟨hNext, hFair⟩
  thave_veil_temporal_lemma sRU := bRUnlock p ⟨hNext, hFair⟩
  thave_veil_temporal_lemma sRRe := bRReact p ⟨hNext, hFair⟩
  thave_veil_temporal_lemma sIR := bIReact p ⟨hNext, hFair⟩
  thave_veil_temporal_lemma sBoot := mBoot p ⟨hNext, hFair, hFin, hAL, hMatch, hPLU, hPL, hTodo, hAct, hN2, hPC2, hW2⟩
  thave tMC : ⌜ pc p = MainCheck ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    tapply tlr_of_imp
    tclear * -
    tmonotone
    unveil_temporal
    all_goals grind
  thave tCA : ⌜ pc p = ResponderClearActionNeeded ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    tapply tlr_of_imp
    tclear * -
    tmonotone
    unveil_temporal
    all_goals grind
  thave tRR := tlr_trans sRR tCA
  thave tRLm : ∀ m : pmap, ((⌜ pc p = ResponderLockAction ⌝ ∧ ⌜ userpmap p = m ⌝) ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝) by
    tintro m
    thave_veil_temporal_lemma x1 := mRLock p m ⟨hNext, hFair, hFin, hAL, hMatch, hPLU, hPL, hTodo, hAct, hN2, hPC2, hW2⟩
    thave y1 := tlr_trans x1 tRR
    tapply tlr_mono y1
    tsplit_ands
    · tclear * -
      tmonotone
      unveil_temporal
      all_goals grind
    · tclear * -
      tmonotone
      tintro x
      tassumption
  thave tRL := tlr_val tRLm
  thave tRD := tlr_trans sRD tRL
  thave tRDMCo := tlr_or tRD tMC
  thave tRDMC : ⌜ pc p = ResponderDeactivate ∨ pc p = MainCheck ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    tapply tlr_mono tRDMCo
    tsplit_ands
    · tclear * -
      tmonotone
      unveil_temporal
      all_goals grind
    · tclear * -
      tmonotone
      tintro x
      tassumption

  thave tRC := tlr_trans sRC tRDMC
  thave tRRe := tlr_trans sRRe tRC
  thave tRRe2 : ⌜ pc p = ResponderReactivate ∧ ¬ actionlock p ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    tapply tlr_mono tRRe
    tsplit_ands
    · tclear * -
      tmonotone
      unveil_temporal
      all_goals grind
    · tclear * -
      tmonotone
      tintro x
      tassumption

  thave tRU := tlr_trans sRU tRRe2
  thave tRCMCo := tlr_or tRC tMC
  thave tRCMC : ⌜ pc p = ResponderCheck ∨ pc p = MainCheck ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    tapply tlr_mono tRCMCo
    tsplit_ands
    · tclear * -
      tmonotone
      unveil_temporal
      all_goals grind
    · tclear * -
      tmonotone
      tintro x
      tassumption

  thave tMHI := tlr_trans sMHI tRCMC
  thave tIR := tlr_trans sIR tMHI
  thave tHSm : ∀ m : pmap, ((⌜ (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ⌝ ∧ ⌜ writepmap p = m ⌝) ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝) by
    tintro m
    thave_veil_temporal_lemma x1 := hHolder p m ⟨hNext, hFair, hFin, hAL, hMatch, hPLU, hPL, hTodo, hAct, hN2, hPC2, hW2⟩
    thave tIR2 : ⌜ pc p = InitiatorReactivate ∧ ¬ plock m ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
      tapply tlr_mono tIR
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    thave y1 := tlr_trans x1 tIR2
    tapply tlr_mono y1
    tsplit_ands
    · tclear * -
      tmonotone
      unveil_temporal
      all_goals grind
    · tclear * -
      tmonotone
      tintro x
      tassumption
  thave tHS := tlr_val tHSm
  thave tLPm : ∀ m : pmap, ((⌜ pc p = InitiatorLockPmap ⌝ ∧ ⌜ writepmap p = m ⌝) ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝) by
    tintro m
    thave_veil_temporal_lemma x1 := mLockPmap p m ⟨hNext, hFair, hFin, hAL, hMatch, hPLU, hPL, hTodo, hAct, hN2, hPC2, hW2⟩
    thave tFS : ⌜ pc p = InitiatorForSend ∧ writepmap p = m ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
      tapply tlr_mono tHS
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    thave y1 := tlr_trans x1 tFS
    tapply tlr_mono y1
    tsplit_ands
    · tclear * -
      tmonotone
      unveil_temporal
      all_goals grind
    · tclear * -
      tmonotone
      tintro x
      tassumption
  thave tLP := tlr_val tLPm
  thave tDe := tlr_trans sDe tLP
  thave tDeMHIo := tlr_or tDe tMHI
  thave tDeMHI : ⌜ pc p = InitiatorDeactivate ∨ pc p = MainHandleInterrupt ⌝ ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝ by
    tapply tlr_mono tDeMHIo
    tsplit_ands
    · tclear * -
      tmonotone
      unveil_temporal
      all_goals grind
    · tclear * -
      tmonotone
      tintro x
      tassumption

  thave tMCh := tlr_trans sMC tDeMHI
  thave tBt := tlr_trans sBoot tMC
  thave tAll : ∀ x : pcLabel, ((⌜ True ⌝ ∧ ⌜ pc p = x ⌝) ↝ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝) by
    tintro x
    rcases pcLabel_EnumClass.complete x with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
    · subst hx
      tapply tlr_mono tBt
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tMC
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tMCh
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tMHI
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tDe
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tLP
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tHS
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tHS
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tHS
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tHS
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tHS
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tHS
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tHS
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tHS
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tHS
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tHS
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tIR
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tRC
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tRD
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tRL
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tRR
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tCA
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tRU
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
    · subst hx
      tapply tlr_mono tRRe
      tsplit_ands
      · tclear * -
        tmonotone
        unveil_temporal
        all_goals grind
      · tclear * -
        tmonotone
        tintro x
        tassumption
  thave tTop := tlr_val tAll
  tapply tlr_ae tTop
  tclear * -
  tmonotone
  unveil_temporal
  all_goals trivial
end

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [NonStarvation]
  set_option veil.temporal.moduleAtoms true in
    tintro hFair
    temporal_named_invariants [TlbALInv, TlbMatchInv, TlbPLUniq, TlbPLInv, TlbTodoInv, TlbActiveInv, TlbPh2Inv_proc_needed, TlbPh2Inv_proc_pc, TlbPh2Inv_proc_waiting]
    thave hFin : □ ⌜ ∃ l : List processor, ∀ c, ¬ pc c = Boot → c ∈ l ⌝ by
      tapply tlr_fin hNext
      tsplit_ands
      · tclear * - hInit
        tintro c
        unveil_temporal
        grind
      · tclear * -
        tintro c d
        tmonotone
        unveil_temporal_wp
        all_goals grind
    tclear hInit
    tintro p
    thave_veil_temporal_lemma hM := mainProgress p ⟨hNext, hFair, hFin, h_TlbALInv, h_TlbMatchInv, h_TlbPLUniq, h_TlbPLInv, h_TlbTodoInv, h_TlbActiveInv, h_TlbPh2Inv_proc_needed, h_TlbPh2Inv_proc_pc, h_TlbPh2Inv_proc_waiting⟩
    tassumption

end ivyTLB
