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

/-! Translation of `Peterson/PetersonModel.tla` and the
    `MutualExclusion` property of `Peterson/PetersonDefs.tla` (theorem wrapper
    `Peterson/Peterson.tla`).

    `ProcSet == {0, 1}` becomes the two-constructor enum `proc`; `turn` ranges
    over the same enum because it is only ever assigned `0` (in `Init`) or
    `Not(self)`. `Not(i)` is inlined as `if i = Proc0 then Proc1 else Proc0`.
    The temporal goal translates the source weak fairness explicitly. -/
veil module PetersonPeterson

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
enum proc = {Proc0, Proc1}
-- The PlusCal labels of process `proc`.
enum pcT = {PcA0, PcA1, PcA2, PcA3a, PcA3b, PcCs, PcA4}

relation flag : proc → Bool
individual turn : proc
function pc : proc → pcT

#gen_state

after_init {
  flag I := false
  turn := Proc0
  pc S := PcA0
}

action a0 (self : proc) {
  require pc self = PcA0
  pc self := PcA1
}

action a1 (self : proc) {
  require pc self = PcA1
  flag self := true
  pc self := PcA2
}

action a2 (self : proc) {
  require pc self = PcA2
  turn := if self = Proc0 then Proc1 else Proc0
  pc self := PcA3a
}

action a3a (self : proc) {
  require pc self = PcA3a
  if flag (if self = Proc0 then Proc1 else Proc0) then
    pc self := PcA3b
  else
    pc self := PcCs
}

action a3b (self : proc) {
  require pc self = PcA3b
  if turn = (if self = Proc0 then Proc1 else Proc0) then
    pc self := PcA3a
  else
    pc self := PcCs
}

action cs (self : proc) {
  require pc self = PcCs
  pc self := PcA4
}

action a4 (self : proc) {
  require pc self = PcA4
  flag self := false
  pc self := PcA0
}

-- `MutualExclusion == ~(pc[0] = "cs" /\ pc[1] = "cs")`
safety [MutualExclusion]
  ¬ (pc Proc0 = PcCs ∧ pc Proc1 = PcCs)

-- `[Next]_vars` permits stuttering in every state.
action stutter { pure () }

-- Each split action changes the process's pc. Weak fairness of proc(i) is
-- continuous enabledness of their union implying infinitely many union steps.
-- PetersonDefs.tla reads pc[0] in Wait(i) for either i.
temporal [Liveness]
  (∀ i : proc, 𝒲ℱ (a0 i ∨ a1 i ∨ a2 i ∨ a3a i ∨ a3b i ∨ cs i ∨ a4 i)) →
  (⌜ pc Proc0 = PcA3a ∨ pc Proc0 = PcA3b ⌝ ↝ ⌜ pc Proc0 = PcCs ⌝) ∧
  (⌜ pc Proc0 = PcA3a ∨ pc Proc0 = PcA3b ⌝ ↝ ⌜ pc Proc1 = PcCs ⌝)

-- lemma module TemporalRules
section
theorem wf_always_enabled {σ : Type} {a : Lentil.action σ} :
    (𝒲ℱ a ∧ □ Enabled a) |-tl- (□ ◇ ⟨a⟩) := by
  intro e i h
  simp only [Lentil.tl_and, Lentil.weak_fairness, Lentil.always, Lentil.eventually,
    Lentil.tl_implies] at h ⊢
  obtain ⟨hwf, hen⟩ := h
  intro k
  apply hwf k
  intro j
  have := hen (k + j)
  rwa [Nat.add_assoc]

theorem always_eventually_leads_to {σ : Type} {p q : Lentil.pred σ} :
    (□ ◇ q) |-tl- (p ↝ q) := by
  intro e i h
  simp only [Lentil.leads_to, Lentil.always, Lentil.eventually, Lentil.tl_implies] at h ⊢
  intro k _
  exact h k

/-- Well-founded progress on a rank `r` toward `goal`: no step raises the rank (or the goal is
  reached), and the group `A` (for ranks outside `useB`) or `B` (inside `useB`), which happens
  infinitely often, lowers it (or reaches the goal). -/
theorem rank_progress {σ : Type} {next : Lentil.action σ} {A B : Lentil.pred σ} {goal : σ → Prop}
    {r : σ → Nat} {useB : Nat → Prop} :
    (□ ⟨next⟩ ∧ □ ◇ A ∧ □ ◇ B ∧
      (∀ n : Nat, □ (⌜fun s => ¬ goal s ∧ r s = n⌝ ∧ ⟨next⟩ → ◯ ⌜fun s => goal s ∨ r s ≤ n⌝)) ∧
      (∀ n : Nat, ⌞¬ useB n⌟ → □ (⌜fun s => ¬ goal s ∧ r s = n⌝ ∧ ⟨next⟩ ∧ A → ◯ ⌜fun s => goal s ∨ r s < n⌝)) ∧
      (∀ n : Nat, ⌞useB n⌟ → □ (⌜fun s => ¬ goal s ∧ r s = n⌝ ∧ ⟨next⟩ ∧ B → ◯ ⌜fun s => goal s ∨ r s < n⌝)))
    |-tl- (□ ◇ ⌜goal⌝) := by
  intro e i h
  simp only [Lentil.tl_and, Lentil.always, Lentil.eventually, Lentil.tl_implies, Lentil.tl_forall,
    Lentil.state_pred, Lentil.action_pred, Lentil.later, Lentil.pure_pred] at h ⊢
  obtain ⟨hnext, hA, hB, hstep, hdecA, hdecB⟩ := h
  have hA' : ∀ k, ∃ m, k ≤ m ∧ A e (i + m) := fun k => by
    obtain ⟨m, hm⟩ := hA k
    exact ⟨k + m, by omega, by simpa [Nat.add_assoc] using hm⟩
  have hB' : ∀ k, ∃ m, k ≤ m ∧ B e (i + m) := fun k => by
    obtain ⟨m, hm⟩ := hB k
    exact ⟨k + m, by omega, by simpa [Nat.add_assoc] using hm⟩
  have hstep' : ∀ k, ¬ goal (e (i + k)) →
      goal (e (i + (k + 1))) ∨ r (e (i + (k + 1))) ≤ r (e (i + k)) := fun k hg => by
    have := hstep (r (e (i + k))) k ⟨⟨hg, rfl⟩, hnext k⟩
    simpa [Nat.add_assoc] using this
  have hdecA' : ∀ k, ¬ useB (r (e (i + k))) → ¬ goal (e (i + k)) → A e (i + k) →
      goal (e (i + (k + 1))) ∨ r (e (i + (k + 1))) < r (e (i + k)) := fun k hu hg ha => by
    have := hdecA (r (e (i + k))) hu k ⟨⟨hg, rfl⟩, hnext k, ha⟩
    simpa [Nat.add_assoc] using this
  have hdecB' : ∀ k, useB (r (e (i + k))) → ¬ goal (e (i + k)) → B e (i + k) →
      goal (e (i + (k + 1))) ∨ r (e (i + (k + 1))) < r (e (i + k)) := fun k hu hg hb => by
    have := hdecB (r (e (i + k))) hu k ⟨⟨hg, rfl⟩, hnext k, hb⟩
    simpa [Nat.add_assoc] using this
  clear hnext hA hB hstep hdecA hdecB
  intro k0
  suffices key : ∀ n k, r (e (i + k)) = n → ∃ m, k ≤ m ∧ goal (e (i + m)) by
    obtain ⟨m, hkm, hm⟩ := key _ k0 rfl
    exact ⟨m - k0, by rw [Nat.add_assoc, Nat.add_sub_cancel' hkm]; exact hm⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k hk
    by_contra hne
    have hne' : ∀ m, k ≤ m → ¬ goal (e (i + m)) := fun m hkm hm => hne ⟨m, hkm, hm⟩
    have hle : ∀ d, r (e (i + (k + d))) ≤ n := by
      intro d
      induction d with
      | zero => simp [hk]
      | succ d ihd =>
        rcases hstep' (k + d) (hne' _ (by omega)) with hg | hr
        · exact absurd hg (hne' _ (by omega))
        · have : k + (d + 1) = k + d + 1 := by omega
          rw [this]; omega
    by_cases hdrop : ∃ d, r (e (i + (k + d))) < n
    · obtain ⟨d, hd⟩ := hdrop
      obtain ⟨m, hkm, hm⟩ := ih _ hd (k + d) rfl
      exact hne ⟨m, by omega, hm⟩
    · have heq : ∀ m, k ≤ m → r (e (i + m)) = n := by
        intro m hkm
        have h1 := hle (m - k)
        have h2 : ¬ r (e (i + (k + (m - k)))) < n := fun h => hdrop ⟨m - k, h⟩
        rw [Nat.add_sub_cancel' hkm] at h1 h2
        omega
      by_cases hu : useB n
      · obtain ⟨m, hkm, hm⟩ := hB' k
        rcases hdecB' m (by rw [heq m hkm]; exact hu) (hne' m hkm) hm with hg | hr
        · exact hne' (m + 1) (by omega) hg
        · rw [heq m hkm, heq (m + 1) (by omega)] at hr; omega
      · obtain ⟨m, hkm, hm⟩ := hA' k
        rcases hdecA' m (by rw [heq m hkm]; exact hu) (hne' m hkm) hm with hg | hr
        · exact hne' (m + 1) (by omega) hg
        · rw [heq m hkm, heq (m + 1) (by omega)] at hr; omega
end

-- PtInv's second conjunct, split: each clause below is one conjunct of the source clause.
-- `Not(i)` is the model's `if i = Proc0 then Proc1 else Proc0`.
invariant [PtInv_flag]
  ∀ i : proc, flag i ↔ (pc i = PcA2 ∨ pc i = PcA3a ∨ pc i = PcA3b ∨ pc i = PcCs ∨ pc i = PcA4)

invariant [PtInv_excl]
  ∀ i : proc, (pc i = PcCs ∨ pc i = PcA4) →
    ¬ (pc (if i = Proc0 then Proc1 else Proc0) = PcCs ∨ pc (if i = Proc0 then Proc1 else Proc0) = PcA4)

invariant [PtInv_turn]
  ∀ i : proc, (pc i = PcCs ∨ pc i = PcA4) →
    (pc (if i = Proc0 then Proc1 else Proc0) = PcA3a ∨ pc (if i = Proc0 then Proc1 else Proc0) = PcA3b) →
    turn = i

-- The model's safety property follows from PtInv_excl in one state (instance i = Proc0).
derive [MutualExclusion] from [PtInv_excl]
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- lemma module PetersonRank
section
/-- Distance of the other process `q` to its `a2` step (which hands the turn to `p`). -/
def pdist {pcT : Type} [DecidableEq pcT] [pcT_EnumClass pcT] (x : pcT) : Nat :=
  if x = PcA2 then 1 else if x = PcA1 then 2 else if x = PcA0 then 3 else
  if x = PcA4 then 4 else if x = PcCs then 5 else if x = PcA3b then 6 else 7

/-- Rank of process `p` (own pc `pp`, other's pc `pq`, turn `t`) on its way to `PcCs`:
  waiting with the turn: 1 (a3b) or 2 (a3a); waiting without the turn: 3..9 (the other process
  must move); not yet waiting: 11..14 (p must move). -/
def prank {proc pcT : Type} [DecidableEq proc] [DecidableEq pcT] [pcT_EnumClass pcT]
    (p : proc) (pp pq : pcT) (t : proc) : Nat :=
  if pp = PcA3a ∨ pp = PcA3b then
    (if t = p then (if pp = PcA3b then 1 else 2) else 2 + pdist pq)
  else 10 + pdist pp
end

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [Liveness]
  set_option veil.temporal.moduleAtoms true in
    tintro hFair
    tclear hInit hInv
    -- Each process's fair group is enabled in every state (every pc value has its action).
    thave hEn : ∀ p : proc, □ Enabled (a0 p ∨ a1 p ∨ a2 p ∨ a3a p ∨ a3b p ∨ cs p ∨ a4 p) by
      tclear * -
      tintro p
      tmonotone
      unveil_temporal
      exact pcT_EnumClass.complete _
    -- So each process takes infinitely many steps.
    thave hF0 := hFair Proc0
    thave hE0 := hEn Proc0
    thave hI0 := wf_always_enabled ⟨hF0, hE0⟩
    tsimp_action_of_pred at hI0
    thave hF1 := hFair Proc1
    thave hE1 := hEn Proc1
    thave hI1 := wf_always_enabled ⟨hF1, hE1⟩
    tsimp_action_of_pred at hI1
    -- Proc0 reaches cs: rank `prank Proc0`, Proc1 must move at ranks 3..9 (Proc0 waits without the turn).
    thave hStep0 : ∀ n : Nat, □ (⌜ ¬ pc Proc0 = PcCs ∧ prank Proc0 (pc Proc0) (pc Proc1) turn = n ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc Proc0 = PcCs ∨ prank Proc0 (pc Proc0) (pc Proc1) turn ≤ n ⌝) by
      tclear * -
      tintro n
      tmonotone
      unveil_temporal_wp
      all_goals (try have hself := proc_EnumClass.complete self)
      all_goals grind (splits := 60) [prank, pdist]
    thave hDecA0 : ∀ n : Nat, ⌞ ¬ (3 ≤ n ∧ n ≤ 9) ⌟ → □ (⌜ ¬ pc Proc0 = PcCs ∧ prank Proc0 (pc Proc0) (pc Proc1) turn = n ⌝ ∧ ⟨ NextStep ⟩ ∧ (⟨ a0 Proc0 ⟩ ∨ ⟨ a1 Proc0 ⟩ ∨ ⟨ a2 Proc0 ⟩ ∨ ⟨ a3a Proc0 ⟩ ∨ ⟨ a3b Proc0 ⟩ ∨ ⟨ cs Proc0 ⟩ ∨ ⟨ a4 Proc0 ⟩) → ◯ ⌜ pc Proc0 = PcCs ∨ prank Proc0 (pc Proc0) (pc Proc1) turn < n ⌝) by
      tclear * -
      tintro n hn
      tmonotone
      unveil_temporal_wp
      all_goals grind (splits := 60) [prank, pdist]
    thave hDecB0 : ∀ n : Nat, ⌞ 3 ≤ n ∧ n ≤ 9 ⌟ → □ (⌜ ¬ pc Proc0 = PcCs ∧ prank Proc0 (pc Proc0) (pc Proc1) turn = n ⌝ ∧ ⟨ NextStep ⟩ ∧ (⟨ a0 Proc1 ⟩ ∨ ⟨ a1 Proc1 ⟩ ∨ ⟨ a2 Proc1 ⟩ ∨ ⟨ a3a Proc1 ⟩ ∨ ⟨ a3b Proc1 ⟩ ∨ ⟨ cs Proc1 ⟩ ∨ ⟨ a4 Proc1 ⟩) → ◯ ⌜ pc Proc0 = PcCs ∨ prank Proc0 (pc Proc0) (pc Proc1) turn < n ⌝) by
      tclear * -
      tintro n hn
      tmonotone
      unveil_temporal_wp
      all_goals grind (splits := 60) [prank, pdist]
    thave hCS0 := rank_progress ⟨hNext, hI0, hI1, hStep0, hDecA0, hDecB0⟩
    -- Proc1 reaches cs: the same argument with the roles swapped.
    thave hStep1 : ∀ n : Nat, □ (⌜ ¬ pc Proc1 = PcCs ∧ prank Proc1 (pc Proc1) (pc Proc0) turn = n ⌝ ∧ ⟨ NextStep ⟩ → ◯ ⌜ pc Proc1 = PcCs ∨ prank Proc1 (pc Proc1) (pc Proc0) turn ≤ n ⌝) by
      tclear * -
      tintro n
      tmonotone
      unveil_temporal_wp
      all_goals (try have hself := proc_EnumClass.complete self)
      all_goals grind (splits := 60) [prank, pdist]
    thave hDecA1 : ∀ n : Nat, ⌞ ¬ (3 ≤ n ∧ n ≤ 9) ⌟ → □ (⌜ ¬ pc Proc1 = PcCs ∧ prank Proc1 (pc Proc1) (pc Proc0) turn = n ⌝ ∧ ⟨ NextStep ⟩ ∧ (⟨ a0 Proc1 ⟩ ∨ ⟨ a1 Proc1 ⟩ ∨ ⟨ a2 Proc1 ⟩ ∨ ⟨ a3a Proc1 ⟩ ∨ ⟨ a3b Proc1 ⟩ ∨ ⟨ cs Proc1 ⟩ ∨ ⟨ a4 Proc1 ⟩) → ◯ ⌜ pc Proc1 = PcCs ∨ prank Proc1 (pc Proc1) (pc Proc0) turn < n ⌝) by
      tclear * -
      tintro n hn
      tmonotone
      unveil_temporal_wp
      all_goals grind (splits := 60) [prank, pdist]
    thave hDecB1 : ∀ n : Nat, ⌞ 3 ≤ n ∧ n ≤ 9 ⌟ → □ (⌜ ¬ pc Proc1 = PcCs ∧ prank Proc1 (pc Proc1) (pc Proc0) turn = n ⌝ ∧ ⟨ NextStep ⟩ ∧ (⟨ a0 Proc0 ⟩ ∨ ⟨ a1 Proc0 ⟩ ∨ ⟨ a2 Proc0 ⟩ ∨ ⟨ a3a Proc0 ⟩ ∨ ⟨ a3b Proc0 ⟩ ∨ ⟨ cs Proc0 ⟩ ∨ ⟨ a4 Proc0 ⟩) → ◯ ⌜ pc Proc1 = PcCs ∨ prank Proc1 (pc Proc1) (pc Proc0) turn < n ⌝) by
      tclear * -
      tintro n hn
      tmonotone
      unveil_temporal_wp
      all_goals grind (splits := 60) [prank, pdist]
    thave hCS1 := rank_progress ⟨hNext, hI1, hI0, hStep1, hDecA1, hDecB1⟩
    -- Each process is in cs infinitely often, so any condition leads to it.
    tsplit_ands
    · tapply always_eventually_leads_to hCS0
    · tapply always_eventually_leads_to hCS1

end PetersonPeterson
