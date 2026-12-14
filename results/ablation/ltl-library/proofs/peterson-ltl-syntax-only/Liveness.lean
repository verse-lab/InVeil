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

-- lemma module PetNat
section
theorem pet_reaches_zero (r : Nat → Nat)
    (mono : ∀ k, r k ≠ 0 → r (k + 1) ≤ r k)
    (progress : ∀ k, r k ≠ 0 → ∃ d, (r (k + d) = r k → r (k + d + 1) < r k)) :
    ∀ k, ∃ d, r (k + d) = 0 := by
  intro k
  suffices H : ∀ n k, r k = n → ∃ d, r (k + d) = 0 from H _ k rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k hk
    by_cases h0 : r k = 0
    · exact ⟨0, by simpa using h0⟩
    · obtain ⟨d, hd⟩ := progress k h0
      by_cases hz : ∃ j, j ≤ d ∧ r (k + j) = 0
      · obtain ⟨j, -, hj⟩ := hz
        exact ⟨j, hj⟩
      · have hz' : ∀ j, j ≤ d → r (k + j) ≠ 0 := fun j hj h => hz ⟨j, hj, h⟩
        have bound : ∀ j, j ≤ d → r (k + j) ≤ r k := by
          intro j
          induction j with
          | zero => intro _; simp
          | succ j ihj =>
            intro hj
            have h1 := ihj (by omega)
            have h2 := mono (k + j) (hz' j (by omega))
            have e1 : k + (j + 1) = k + j + 1 := by omega
            rw [e1]
            omega
        rcases Nat.lt_or_eq_of_le (bound d (Nat.le_refl d)) with hlt | heq
        · obtain ⟨d', hd'⟩ := ih (r (k + d)) (by omega) (k + d) rfl
          exact ⟨d + d', by rw [← Nat.add_assoc]; exact hd'⟩
        · have hlt := hd heq
          obtain ⟨d', hd'⟩ := ih (r (k + d + 1)) (by omega) (k + d + 1) rfl
          refine ⟨d + 1 + d', ?_⟩
          have e2 : k + (d + 1 + d') = k + d + 1 + d' := by omega
          rw [e2]
          exact hd'

theorem pet_ite_elim {c : Prop} {inst : Decidable c} {A B R : Prop}
    (h : @ite Prop c inst A B) (ht : c → A → R) (hf : ¬ c → B → R) : R := by
  by_cases hc : c
  · rw [if_pos hc] at h
    exact ht hc h
  · rw [if_neg hc] at h
    exact hf hc h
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

-- The model's safety property, in one state from PtInv_excl at i = Proc0:
-- pc Proc0 = PcCs makes pc Proc1 ∉ {PcCs, PcA4}.
derive [MutualExclusion] from [PtInv_excl]
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- lemma module PetRank
section
def petRank {proc pcT : Type} [DecidableEq proc] [DecidableEq pcT] [proc_EnumClass proc] [pcT_EnumClass pcT]
    (p : proc) (P : proc → pcT) (T : proc) : Nat :=
  if P p = PcCs then 0
  else if P p = PcA3b ∧ T = p then 1
  else if P p = PcA3a ∧ T = p then 2
  else if P p = PcA3a ∨ P p = PcA3b then
    (if P (if p = Proc0 then Proc1 else Proc0) = PcA2 then 3
     else if P (if p = Proc0 then Proc1 else Proc0) = PcA1 then 4
     else if P (if p = Proc0 then Proc1 else Proc0) = PcA0 then 5
     else if P (if p = Proc0 then Proc1 else Proc0) = PcA4 then 6
     else if P (if p = Proc0 then Proc1 else Proc0) = PcCs then 7
     else if P (if p = Proc0 then Proc1 else Proc0) = PcA3b then 8 else 9)
  else if P p = PcA2 then 10
  else if P p = PcA1 then 11
  else if P p = PcA0 then 12
  else 13

def petHelper {proc : Type} [DecidableEq proc] [proc_EnumClass proc] (p : proc) (r : Nat) : proc :=
  if 3 ≤ r ∧ r ≤ 9 then (if p = Proc0 then Proc1 else Proc0) else p

def petHStep {proc pcT : Type} [DecidableEq proc] [DecidableEq pcT] [proc_EnumClass proc] [pcT_EnumClass pcT]
    (h : proc) (P : proc → pcT) (T : proc) (P' : proc → pcT) (T' : proc) : Prop :=
  P' (if h = Proc0 then Proc1 else Proc0) = P (if h = Proc0 then Proc1 else Proc0) ∧
  ((P h = PcA0 ∧ P' h = PcA1 ∧ T' = T) ∨
   (P h = PcA1 ∧ P' h = PcA2 ∧ T' = T) ∨
   (P h = PcA2 ∧ P' h = PcA3a ∧ T' = (if h = Proc0 then Proc1 else Proc0)) ∨
   (P h = PcA3a ∧ (P' h = PcA3b ∨ P' h = PcCs) ∧ T' = T) ∨
   (P h = PcA3b ∧ T = (if h = Proc0 then Proc1 else Proc0) ∧ P' h = PcA3a ∧ T' = T) ∨
   (P h = PcA3b ∧ ¬ T = (if h = Proc0 then Proc1 else Proc0) ∧ P' h = PcCs ∧ T' = T) ∨
   (P h = PcCs ∧ P' h = PcA4 ∧ T' = T) ∨
   (P h = PcA4 ∧ P' h = PcA0 ∧ T' = T))

theorem pet_ne_other {proc : Type} [DecidableEq proc] [proc_EnumClass proc] (h : proc) :
    h ≠ (if h = Proc0 then Proc1 else Proc0) := by
  grind

theorem pet_upd_self {proc pcT : Type} [DecidableEq proc] (h : proc) (v : pcT) (P : proc → pcT) :
    (fun x => if (decide (h = x) && true) = true then v else P x) h = v := by
  simp

theorem pet_upd_other {proc pcT : Type} [DecidableEq proc] (h y : proc) (v : pcT) (P : proc → pcT)
    (hne : h ≠ y) :
    (fun x => if (decide (h = x) && true) = true then v else P x) y = P y := by
  simp [hne]

theorem petHStep_a0 {proc pcT : Type} [DecidableEq proc] [DecidableEq pcT] [proc_EnumClass proc] [pcT_EnumClass pcT]
    (h : proc) (P P' : proc → pcT) (T T' : proc) (hg : P h = PcA0) (hT : T = T')
    (hP : (fun x => if (decide (h = x) && true) = true then PcA1 else P x) = P') :
    petHStep h P T P' T' := by
  subst hT hP
  exact ⟨pet_upd_other _ _ _ _ (pet_ne_other h), Or.inl ⟨hg, pet_upd_self _ _ _, rfl⟩⟩

theorem petHStep_a1 {proc pcT : Type} [DecidableEq proc] [DecidableEq pcT] [proc_EnumClass proc] [pcT_EnumClass pcT]
    (h : proc) (P P' : proc → pcT) (T T' : proc) (hg : P h = PcA1) (hT : T = T')
    (hP : (fun x => if (decide (h = x) && true) = true then PcA2 else P x) = P') :
    petHStep h P T P' T' := by
  subst hT hP
  exact ⟨pet_upd_other _ _ _ _ (pet_ne_other h), Or.inr (Or.inl ⟨hg, pet_upd_self _ _ _, rfl⟩)⟩

theorem petHStep_a2 {proc pcT : Type} [DecidableEq proc] [DecidableEq pcT] [proc_EnumClass proc] [pcT_EnumClass pcT]
    (h : proc) (P P' : proc → pcT) (T T' : proc) (hg : P h = PcA2)
    (hT : (if true = true then (if h = Proc0 then Proc1 else Proc0) else T) = T')
    (hP : (fun x => if (decide (h = x) && true) = true then PcA3a else P x) = P') :
    petHStep h P T P' T' := by
  subst hT hP
  refine ⟨pet_upd_other _ _ _ _ (pet_ne_other h), Or.inr (Or.inr (Or.inl ⟨hg, pet_upd_self _ _ _, ?_⟩))⟩
  simp

theorem petHStep_a3a {proc pcT : Type} [DecidableEq proc] [DecidableEq pcT] [proc_EnumClass proc] [pcT_EnumClass pcT]
    (h : proc) (P P' : proc → pcT) (T T' : proc) (hg : P h = PcA3a) (hT : T = T')
    (hP : (fun x => if (decide (h = x) && true) = true then PcA3b else P x) = P' ∨
          (fun x => if (decide (h = x) && true) = true then PcCs else P x) = P') :
    petHStep h P T P' T' := by
  subst hT
  rcases hP with hP | hP <;> subst hP
  · exact ⟨pet_upd_other _ _ _ _ (pet_ne_other h),
      Or.inr (Or.inr (Or.inr (Or.inl ⟨hg, Or.inl (pet_upd_self _ _ _), rfl⟩)))⟩
  · exact ⟨pet_upd_other _ _ _ _ (pet_ne_other h),
      Or.inr (Or.inr (Or.inr (Or.inl ⟨hg, Or.inr (pet_upd_self _ _ _), rfl⟩)))⟩

theorem petHStep_a3b_t {proc pcT : Type} [DecidableEq proc] [DecidableEq pcT] [proc_EnumClass proc] [pcT_EnumClass pcT]
    (h : proc) (P P' : proc → pcT) (T T' : proc) (hg : P h = PcA3b)
    (hc : T = (if h = Proc0 then Proc1 else Proc0)) (hT : T = T')
    (hP : (fun x => if (decide (h = x) && true) = true then PcA3a else P x) = P') :
    petHStep h P T P' T' := by
  subst hT hP
  exact ⟨pet_upd_other _ _ _ _ (pet_ne_other h),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hg, hc, pet_upd_self _ _ _, rfl⟩))))⟩

theorem petHStep_a3b_f {proc pcT : Type} [DecidableEq proc] [DecidableEq pcT] [proc_EnumClass proc] [pcT_EnumClass pcT]
    (h : proc) (P P' : proc → pcT) (T T' : proc) (hg : P h = PcA3b)
    (hc : ¬ T = (if h = Proc0 then Proc1 else Proc0)) (hT : T = T')
    (hP : (fun x => if (decide (h = x) && true) = true then PcCs else P x) = P') :
    petHStep h P T P' T' := by
  subst hT hP
  exact ⟨pet_upd_other _ _ _ _ (pet_ne_other h),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hg, hc, pet_upd_self _ _ _, rfl⟩)))))⟩

theorem petHStep_cs {proc pcT : Type} [DecidableEq proc] [DecidableEq pcT] [proc_EnumClass proc] [pcT_EnumClass pcT]
    (h : proc) (P P' : proc → pcT) (T T' : proc) (hg : P h = PcCs) (hT : T = T')
    (hP : (fun x => if (decide (h = x) && true) = true then PcA4 else P x) = P') :
    petHStep h P T P' T' := by
  subst hT hP
  exact ⟨pet_upd_other _ _ _ _ (pet_ne_other h),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hg, pet_upd_self _ _ _, rfl⟩))))))⟩

theorem petHStep_a4 {proc pcT : Type} [DecidableEq proc] [DecidableEq pcT] [proc_EnumClass proc] [pcT_EnumClass pcT]
    (h : proc) (P P' : proc → pcT) (T T' : proc) (hg : P h = PcA4) (hT : T = T')
    (hP : (fun x => if (decide (h = x) && true) = true then PcA0 else P x) = P') :
    petHStep h P T P' T' := by
  subst hT hP
  exact ⟨pet_upd_other _ _ _ _ (pet_ne_other h),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hg, pet_upd_self _ _ _, rfl⟩))))))⟩

theorem petRank_zero {proc pcT : Type} [DecidableEq proc] [DecidableEq pcT] [proc_EnumClass proc] [pcT_EnumClass pcT]
    (p : proc) (P : proc → pcT) (T : proc) (h : petRank p P T = 0) : P p = PcCs := by
  unfold petRank at h
  grind

theorem pet_other0 {proc : Type} [DecidableEq proc] [proc_EnumClass proc] :
    (if (Proc0 : proc) = Proc0 then Proc1 else Proc0) = (Proc1 : proc) := by
  simp

theorem pet_other1 {proc : Type} [DecidableEq proc] [proc_EnumClass proc] :
    (if (Proc1 : proc) = Proc0 then Proc1 else Proc0) = (Proc0 : proc) := by
  have h10 : (Proc1 : proc) ≠ Proc0 := by grind
  simp [h10]

theorem petRank_mono {proc pcT : Type} [DecidableEq proc] [DecidableEq pcT] [proc_EnumClass proc] [pcT_EnumClass pcT]
    (p h : proc) (P P' : proc → pcT) (T T' : proc)
    (hs : petHStep h P T P' T') (h0 : petRank p P T ≠ 0) :
    petRank p P' T' ≤ petRank p P T := by
  unfold petHStep at hs
  unfold petRank at *
  rcases proc_EnumClass.complete p with rfl | rfl <;>
  rcases proc_EnumClass.complete h with rfl | rfl <;>
  simp only [pet_other0, pet_other1] at * <;>
  obtain ⟨hq, hs⟩ := hs <;>
  rcases hs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
  grind (splits := 40)

theorem petRank_helper {proc pcT : Type} [DecidableEq proc] [DecidableEq pcT] [proc_EnumClass proc] [pcT_EnumClass pcT]
    (p h : proc) (P P' : proc → pcT) (T T' : proc)
    (hs : petHStep h P T P' T') (h0 : petRank p P T ≠ 0) (hh : h = petHelper p (petRank p P T)) :
    petRank p P' T' < petRank p P T := by
  unfold petHelper at hh
  unfold petHStep at hs
  unfold petRank at *
  rcases proc_EnumClass.complete p with rfl | rfl <;>
  rcases proc_EnumClass.complete h with rfl | rfl <;>
  simp only [pet_other0, pet_other1] at * <;>
  obtain ⟨hq, hs⟩ := hs <;>
  rcases hs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
  grind (splits := 40)
end

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [Liveness]
  generalize readFrom th = t
  cases t
  simp only [Lentil.tl_implies, Lentil.tl_and, Lentil.leads_to, Lentil.always, Lentil.eventually,
    Lentil.state_pred, Lentil.tl_forall, Lentil.weak_fairness, Lentil.tl_enabled, Lentil.enabled,
    Lentil.action_pred, Lentil.action_of_pred, Lentil.tl_or]
  intro hFair
  have hAct : ∀ (h : proc) (s s' : σ),
      (a0.ext.tr ρ σ proc pcT χ h th s s' ∨ a1.ext.tr ρ σ proc pcT χ h th s s' ∨
        a2.ext.tr ρ σ proc pcT χ h th s s' ∨ a3a.ext.tr ρ σ proc pcT χ h th s s' ∨
        a3b.ext.tr ρ σ proc pcT χ h th s s' ∨ cs.ext.tr ρ σ proc pcT χ h th s s' ∨
        a4.ext.tr ρ σ proc pcT χ h th s s') →
      petHStep h ((χ_rep State.Label.pc).get (getFrom s).pc) ((χ_rep State.Label.turn).get (getFrom s).turn)
        ((χ_rep State.Label.pc).get (getFrom s').pc) ((χ_rep State.Label.turn).get (getFrom s').turn) := by
    intro h s s' hs
    rcases hs with hs | hs | hs | hs | hs | hs | hs
    · have hA := a0.ext.tr_abstract _ _ _ _ _ _ _ _ _ hs
      unfold a0.ext.tr at hA
      veil_dsimp +instances only [nextSimp] at hA
      obtain ⟨hg, hA⟩ := hA
      obtain ⟨-, hT, hP⟩ := State.mk.inj hA
      exact petHStep_a0 h _ _ _ _ hg hT hP
    · have hA := a1.ext.tr_abstract _ _ _ _ _ _ _ _ _ hs
      unfold a1.ext.tr at hA
      veil_dsimp +instances only [nextSimp] at hA
      obtain ⟨hg, hA⟩ := hA
      obtain ⟨-, hT, hP⟩ := State.mk.inj hA
      exact petHStep_a1 h _ _ _ _ hg hT hP
    · have hA := a2.ext.tr_abstract _ _ _ _ _ _ _ _ _ hs
      unfold a2.ext.tr at hA
      veil_dsimp +instances only [nextSimp] at hA
      obtain ⟨hg, hA⟩ := hA
      obtain ⟨-, hT, hP⟩ := State.mk.inj hA
      exact petHStep_a2 h _ _ _ _ hg hT hP
    · have hA := a3a.ext.tr_abstract _ _ _ _ _ _ _ _ _ hs
      unfold a3a.ext.tr at hA
      veil_dsimp +instances only [nextSimp] at hA
      obtain ⟨hg, hA⟩ := hA
      refine pet_ite_elim hA (fun _ hA => ?_) (fun _ hA => ?_)
      · obtain ⟨-, hT, hP⟩ := State.mk.inj hA
        exact petHStep_a3a h _ _ _ _ hg hT (Or.inl hP)
      · obtain ⟨-, hT, hP⟩ := State.mk.inj hA
        exact petHStep_a3a h _ _ _ _ hg hT (Or.inr hP)
    · have hA := a3b.ext.tr_abstract _ _ _ _ _ _ _ _ _ hs
      unfold a3b.ext.tr at hA
      veil_dsimp +instances only [nextSimp] at hA
      obtain ⟨hg, hA⟩ := hA
      refine pet_ite_elim hA (fun hc hA => ?_) (fun hc hA => ?_)
      · obtain ⟨-, hT, hP⟩ := State.mk.inj hA
        exact petHStep_a3b_t h _ _ _ _ hg hc hT hP
      · obtain ⟨-, hT, hP⟩ := State.mk.inj hA
        exact petHStep_a3b_f h _ _ _ _ hg hc hT hP
    · have hA := cs.ext.tr_abstract _ _ _ _ _ _ _ _ _ hs
      unfold cs.ext.tr at hA
      veil_dsimp +instances only [nextSimp] at hA
      obtain ⟨hg, hA⟩ := hA
      obtain ⟨-, hT, hP⟩ := State.mk.inj hA
      exact petHStep_cs h _ _ _ _ hg hT hP
    · have hA := a4.ext.tr_abstract _ _ _ _ _ _ _ _ _ hs
      unfold a4.ext.tr at hA
      veil_dsimp +instances only [nextSimp] at hA
      obtain ⟨hg, hA⟩ := hA
      obtain ⟨-, hT, hP⟩ := State.mk.inj hA
      exact petHStep_a4 h _ _ _ _ hg hT hP
  have hNx : ∀ k,
      ((χ_rep State.Label.pc).get (getFrom (e (i + k + 1))).pc = (χ_rep State.Label.pc).get (getFrom (e (i + k))).pc ∧
        (χ_rep State.Label.turn).get (getFrom (e (i + k + 1))).turn = (χ_rep State.Label.turn).get (getFrom (e (i + k))).turn) ∨
      ∃ h, petHStep h ((χ_rep State.Label.pc).get (getFrom (e (i + k))).pc)
        ((χ_rep State.Label.turn).get (getFrom (e (i + k))).turn)
        ((χ_rep State.Label.pc).get (getFrom (e (i + k + 1))).pc)
        ((χ_rep State.Label.turn).get (getFrom (e (i + k + 1))).turn) := by
    intro k
    have hS := hNext k
    simp only [Lentil.always, Lentil.action_pred] at hS
    unfold NextStep NextTr at hS
    obtain ⟨lbl, hS⟩ := hS
    cases lbl with
    | a0 h => exact Or.inr ⟨h, hAct h _ _ (Or.inl hS)⟩
    | a1 h => exact Or.inr ⟨h, hAct h _ _ (Or.inr (Or.inl hS))⟩
    | a2 h => exact Or.inr ⟨h, hAct h _ _ (Or.inr (Or.inr (Or.inl hS)))⟩
    | a3a h => exact Or.inr ⟨h, hAct h _ _ (Or.inr (Or.inr (Or.inr (Or.inl hS))))⟩
    | a3b h => exact Or.inr ⟨h, hAct h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hS)))))⟩
    | cs h => exact Or.inr ⟨h, hAct h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hS))))))⟩
    | a4 h => exact Or.inr ⟨h, hAct h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hS))))))⟩
    | stutter =>
      have hA := stutter.ext.tr_abstract _ _ _ _ _ _ _ _ hS
      unfold stutter.ext.tr at hA
      veil_dsimp +instances only [nextSimp] at hA
      obtain ⟨-, hT, hP⟩ := State.mk.inj hA
      exact Or.inl ⟨hP.symm, hT.symm⟩
  have hEn : ∀ (h : proc) (s : σ), ∃ s',
      a0.ext.tr ρ σ proc pcT χ h th s s' ∨ a1.ext.tr ρ σ proc pcT χ h th s s' ∨
      a2.ext.tr ρ σ proc pcT χ h th s s' ∨ a3a.ext.tr ρ σ proc pcT χ h th s s' ∨
      a3b.ext.tr ρ σ proc pcT χ h th s s' ∨ cs.ext.tr ρ σ proc pcT χ h th s s' ∨
      a4.ext.tr ρ σ proc pcT χ h th s s' := by
    intro h s
    rcases pcT_EnumClass.complete ((χ_rep State.Label.pc).get (getFrom s).pc h) with hc | hc | hc | hc | hc | hc | hc
    · have E : Transition.enabled (a0.ext.tr ρ σ proc pcT χ h) th s := by
        rw [a0.ext.enabled_local_eq]
        unfold a0.ext.enabled
        veil_dsimp +instances only [nextSimp]
        exact ⟨hc, not_false⟩
      obtain ⟨s', hs'⟩ := E
      exact ⟨s', Or.inl hs'⟩
    · have E : Transition.enabled (a1.ext.tr ρ σ proc pcT χ h) th s := by
        rw [a1.ext.enabled_local_eq]
        unfold a1.ext.enabled
        veil_dsimp +instances only [nextSimp]
        exact ⟨hc, not_false⟩
      obtain ⟨s', hs'⟩ := E
      exact ⟨s', Or.inr (Or.inl hs')⟩
    · have E : Transition.enabled (a2.ext.tr ρ σ proc pcT χ h) th s := by
        rw [a2.ext.enabled_local_eq]
        unfold a2.ext.enabled
        veil_dsimp +instances only [nextSimp]
        exact ⟨hc, not_false⟩
      obtain ⟨s', hs'⟩ := E
      exact ⟨s', Or.inr (Or.inr (Or.inl hs'))⟩
    · have E : Transition.enabled (a3a.ext.tr ρ σ proc pcT χ h) th s := by
        rw [a3a.ext.enabled_local_eq]
        unfold a3a.ext.enabled
        veil_dsimp +instances only [nextSimp]
        exact ⟨hc, not_false⟩
      obtain ⟨s', hs'⟩ := E
      exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inl hs')))⟩
    · have E : Transition.enabled (a3b.ext.tr ρ σ proc pcT χ h) th s := by
        rw [a3b.ext.enabled_local_eq]
        unfold a3b.ext.enabled
        veil_dsimp +instances only [nextSimp]
        exact ⟨hc, not_false⟩
      obtain ⟨s', hs'⟩ := E
      exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs'))))⟩
    · have E : Transition.enabled (cs.ext.tr ρ σ proc pcT χ h) th s := by
        rw [cs.ext.enabled_local_eq]
        unfold cs.ext.enabled
        veil_dsimp +instances only [nextSimp]
        exact ⟨hc, not_false⟩
      obtain ⟨s', hs'⟩ := E
      exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs')))))⟩
    · have E : Transition.enabled (a4.ext.tr ρ σ proc pcT χ h) th s := by
        rw [a4.ext.enabled_local_eq]
        unfold a4.ext.enabled
        veil_dsimp +instances only [nextSimp]
        exact ⟨hc, not_false⟩
      obtain ⟨s', hs'⟩ := E
      exact ⟨s', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hs')))))⟩
  have key : ∀ p : proc, ∀ n, ∃ d, (χ_rep State.Label.pc).get (getFrom (e (i + n + d))).pc p = PcCs := by
    intro p n
    obtain ⟨d, hd⟩ := pet_reaches_zero
      (fun k => petRank p ((χ_rep State.Label.pc).get (getFrom (e (i + k))).pc)
        ((χ_rep State.Label.turn).get (getFrom (e (i + k))).turn))
      (by
        intro k hk
        show petRank p ((χ_rep State.Label.pc).get (getFrom (e (i + k + 1))).pc)
          ((χ_rep State.Label.turn).get (getFrom (e (i + k + 1))).turn) ≤ _
        rcases hNx k with ⟨hP, hT⟩ | ⟨h, hs⟩
        · rw [hP, hT]
        · exact petRank_mono p h _ _ _ _ hs hk)
      (by
        intro k hk
        obtain ⟨d, hd⟩ := hFair (petHelper p (petRank p ((χ_rep State.Label.pc).get (getFrom (e (i + k))).pc)
          ((χ_rep State.Label.turn).get (getFrom (e (i + k))).turn))) k (fun j => hEn _ _)
        have hs := hAct _ _ _ hd
        refine ⟨d, ?_⟩
        have e1 : i + (k + d) = i + k + d := by omega
        have e2 : i + (k + d + 1) = i + k + d + 1 := by omega
        rw [e1, e2]
        intro heq
        have h1 := petRank_helper p _ _ _ _ _ hs (by rw [heq]; exact hk) (by rw [heq])
        omega)
      n
    refine ⟨d, ?_⟩
    rw [Nat.add_assoc]
    exact petRank_zero p _ _ hd
  constructor
  · intro k _
    exact key Proc0 k
  · intro k _
    exact key Proc1 k

end PetersonPeterson
