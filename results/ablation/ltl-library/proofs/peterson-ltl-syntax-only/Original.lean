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

#shrink_vc_premises "results/ablation/ltl-library/proofs/peterson-ltl-syntax-only/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end PetersonPeterson
