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

-- The model's safety property follows in one state from PtInv_excl at i = Proc0.
derive [MutualExclusion] from [PtInv_excl]
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- lemma module PetRank
section
/-- Progress rank of process `p` towards its critical section, from `pc p` (`pp`), the other
process's `pc` (`pq`) and `turn` (`t`). 0 exactly at `pc p = PcCs`. -/
def rkOf {proc pcT : Type} [DecidableEq proc] [DecidableEq pcT] [proc_EnumClass proc] [pcT_EnumClass pcT]
    (p : proc) (pp pq : pcT) (t : proc) : Nat :=
  if pp = PcCs then 0
  else if pp = PcA3a ∨ pp = PcA3b then
    (if t = p then (if pp = PcA3a then 2 else 1)
     else if pq = PcA2 then 3 else if pq = PcA1 then 4 else if pq = PcA0 then 5
     else if pq = PcA4 then 6 else if pq = PcCs then 7 else if pq = PcA3b then 8 else 9)
  else if pp = PcA2 then 11 else if pp = PcA1 then 12 else if pp = PcA0 then 13 else 14

/-- The process whose steps decrease `rkOf p` at rank `m`. -/
def hlpOf {proc : Type} [DecidableEq proc] [proc_EnumClass proc] (p : proc) (m : Nat) : proc :=
  if 3 ≤ m ∧ m ≤ 9 then (if p = Proc0 then Proc1 else Proc0) else p

theorem rkOf_zero {proc pcT : Type} [DecidableEq proc] [DecidableEq pcT] [proc_EnumClass proc] [pcT_EnumClass pcT]
    (p : proc) (pp pq : pcT) (t : proc) : rkOf p pp pq t = 0 ↔ pp = PcCs := by
  unfold rkOf
  constructor
  · intro h
    by_contra hne
    simp only [hne, if_false] at h
    split_ifs at h <;> omega
  · intro h
    simp [h]
end

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [Liveness]
  set_option maxHeartbeats 40000000 in
  set_option veil.temporal.moduleAtoms true in
    intro hFair
    have hd : (Proc0 : proc) ≠ Proc1 := by grind
    have hA : ∀ (p : proc) (m k : Nat),
        [tlfml| ⌜ pc p ≠ PcCs ∧ rkOf p (pc p) (pc (if p = Proc0 then Proc1 else Proc0)) turn = m ⌝ ∧ ⟨ NextStep ⟩] e (i + k) →
        [tlfml| ◯ ⌜ pc p = PcCs ∨ rkOf p (pc p) (pc (if p = Proc0 then Proc1 else Proc0)) turn ≤ m ⌝] e (i + k) := by
      intro p m k ⟨h1, h2⟩
      simp only [Lentil.later, Lentil.state_pred, Lentil.action_pred, NextStep, NextTr] at h1 h2 ⊢
      obtain ⟨label, h2⟩ := h2
      generalize e (i + k) = s at *
      generalize e (i + k + 1) = s' at *
      cases label
      case stutter =>
        simp only [nextSimp, substateSimp] at h2
        subst h2
        omega
      all_goals (
        rename_i self
        simp only [nextSimp, substateSimp] at h2
        obtain ⟨hg, h2⟩ := h2
        try split_ifs at h2
        all_goals (
          subst h2
          simp only [IsSubStateOf.getFrom_setIn_idempotent]
          open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.pc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.turn).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.flag).get_setSingle (by infer_instance_for_iterated_prod)]
          open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
          rcases proc_EnumClass.complete p with rfl | rfl <;> rcases proc_EnumClass.complete self with rfl | rfl <;>
            simp -failIfUnchanged only [hd, Ne.symm hd, ↓reduceIte] at * ))
      all_goals (first | grind [rkOf] | grind (splits := 40) [rkOf])
    have hB : ∀ (p : proc) (m k : Nat),
        [tlfml| ⌜ pc p ≠ PcCs ∧ rkOf p (pc p) (pc (if p = Proc0 then Proc1 else Proc0)) turn = m ⌝ ∧
          (⟨ a0 (hlpOf p m) ⟩ ∨ ⟨ a1 (hlpOf p m) ⟩ ∨ ⟨ a2 (hlpOf p m) ⟩ ∨ ⟨ a3a (hlpOf p m) ⟩ ∨ ⟨ a3b (hlpOf p m) ⟩ ∨ ⟨ cs (hlpOf p m) ⟩ ∨ ⟨ a4 (hlpOf p m) ⟩)] e (i + k) →
        [tlfml| ◯ ⌜ pc p = PcCs ∨ rkOf p (pc p) (pc (if p = Proc0 then Proc1 else Proc0)) turn < m ⌝] e (i + k) := by
      intro p m k ⟨h1, h2⟩
      simp only [Lentil.later, Lentil.state_pred, Lentil.action_pred, Lentil.tl_or] at h1 h2 ⊢
      generalize e (i + k) = s at *
      generalize e (i + k + 1) = s' at *
      generalize hx : hlpOf p m = x at *
      rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2
      all_goals (
        simp only [nextSimp, substateSimp] at h2
        obtain ⟨hg, h2⟩ := h2
        try split_ifs at h2
        all_goals (
          subst h2
          simp only [IsSubStateOf.getFrom_setIn_idempotent]
          open Classical in veil_simp +instances only [(χ_rep_lawful State.Label.pc).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.turn).get_setSingle (by infer_instance_for_iterated_prod), (χ_rep_lawful State.Label.flag).get_setSingle (by infer_instance_for_iterated_prod)]
          open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
          rcases proc_EnumClass.complete p with rfl | rfl <;> rcases proc_EnumClass.complete x with rfl | rfl <;>
            simp -failIfUnchanged only [hd, Ne.symm hd, ↓reduceIte] at * ))
      all_goals (first | grind [rkOf, hlpOf] | grind (splits := 40) [rkOf, hlpOf])
    have hC : ∀ (x : proc) (k : Nat),
        [tlfml| Enabled (a0 x ∨ a1 x ∨ a2 x ∨ a3a x ∨ a3b x ∨ cs x ∨ a4 x)] e (i + k) := by
      intro x k
      simp only [Lentil.tl_enabled, Lentil.state_pred, Lentil.enabled, action_of_pred_simp, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]
      generalize e (i + k) = s
      simp only [nextSimp, substateSimp]
      simp only [exists_or, exists_and_left, exists_eq', and_true]
      have exIte : ∀ (c : Prop) (inst : Decidable c) (t1 t2 : σ), ∃ s' : σ, @ite Prop c inst (t1 = s') (t2 = s') := by
        intro c inst t1 t2
        by_cases hc : c
        · exact ⟨t1, by simp [hc]⟩
        · exact ⟨t2, by simp [hc]⟩
      simp only [exIte, and_true]
      exact pcT_EnumClass.complete _
    have key : ∀ p : proc, [tlfml| ∀ m, ⌜ rkOf p (pc p) (pc (if p = Proc0 then Proc1 else Proc0)) turn = m ⌝ ↝ ⌜ pc p = PcCs ⌝] e i := by
      intro p
      apply Lentil.leads_to_lattice (show WellFounded (· < ·) from Nat.lt_wfRel.wf) _ _ e i
      intro m
      by_cases hm : m = 0
      · subst hm
        intro k hk
        refine ⟨0, Or.inl ?_⟩
        simp only [Lentil.state_pred, Nat.add_zero] at hk ⊢
        exact (rkOf_zero _ _ _ _).mp hk
      · refine Lentil.wf1_original' _ _ e i ⟨?_, ?_, ?_⟩ hNext (hFair (hlpOf p m))
        · rintro k ⟨hk, hstep⟩
          have hpc : [tlfml| ⌜ pc p ≠ PcCs ∧ rkOf p (pc p) (pc (if p = Proc0 then Proc1 else Proc0)) turn = m ⌝] e (i + k) := by
            simp only [Lentil.state_pred] at hk ⊢
            exact ⟨fun h => hm (hk ▸ (rkOf_zero _ _ _ _).mpr h), hk⟩
          have h := hA p m k ⟨hpc, hstep⟩
          simp only [Lentil.later, Lentil.tl_or, Lentil.tl_exists, Lentil.tl_and, Lentil.pure_pred, Lentil.state_pred, substateSimp] at h ⊢
          rcases h with h | h
          · exact Or.inr (Or.inl h)
          · rcases Nat.lt_or_eq_of_le h with h | h
            · exact Or.inr (Or.inr ⟨_, h, rfl⟩)
            · exact Or.inl h
        · rintro k ⟨hk, -, hstep⟩
          have hpc : [tlfml| ⌜ pc p ≠ PcCs ∧ rkOf p (pc p) (pc (if p = Proc0 then Proc1 else Proc0)) turn = m ⌝] e (i + k) := by
            simp only [Lentil.state_pred] at hk ⊢
            exact ⟨fun h => hm (hk ▸ (rkOf_zero _ _ _ _).mpr h), hk⟩
          have h := hB p m k ⟨hpc, hstep⟩
          simp only [Lentil.later, Lentil.tl_or, Lentil.tl_exists, Lentil.tl_and, Lentil.pure_pred, Lentil.state_pred, substateSimp] at h ⊢
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨_, h, rfl⟩
        · intro k _
          exact hC (hlpOf p m) k
    have cover : ∀ p : proc, [tlfml| ⌜ pc Proc0 = PcA3a ∨ pc Proc0 = PcA3b ⌝ ⇒ ∃ m, ⌜ rkOf p (pc p) (pc (if p = Proc0 then Proc1 else Proc0)) turn = m ⌝] e i := by
      intro p k _
      simp only [Lentil.tl_exists, Lentil.state_pred]
      exact ⟨_, rfl⟩
    refine ⟨?_, ?_⟩
    · exact Lentil.leads_to_conseq_lhs e i (cover Proc0) (Lentil.leads_to_exists_lhs' e i (key Proc0))
    · exact Lentil.leads_to_conseq_lhs e i (cover Proc1) (Lentil.leads_to_exists_lhs' e i (key Proc1))

end PetersonPeterson
