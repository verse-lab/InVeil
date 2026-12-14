import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.ablation.«premise-selection».proofs.«openaddressing-premises-off».Original
import results.ablation.«premise-selection».proofs.«openaddressing-premises-off».V1
import VeilChain.Audit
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

section
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
set_option veil.smt.trust false
set_option linter.unusedVariables false
open Classical Veil

namespace Step_1

@[chain_leaf]
theorem «assumptions».ab_neg
    (writer : Type)
    [inst : Inhabited writer]
    (intSeq : Type)
    [inst_1 : Inhabited intSeq]
    (pcT : Type)
    [inst_2 : Inhabited pcT]
    [fingerprints : TLA.TSeq ℤ intSeq]
    [pcT_Enum : OpenAddress_v0.pcT_EnumClass pcT] :
    ∀ a < 0, absI a = 0 - a := by
  intro a ha
  simp only [absI]
  rw [if_pos ha]
  omega

@[chain_leaf]
theorem «assumptions».md_range
    (writer : Type)
    [inst : Inhabited writer]
    (intSeq : Type)
    [inst_1 : Inhabited intSeq]
    (pcT : Type)
    [inst_2 : Inhabited pcT]
    [fingerprints : TLA.TSeq ℤ intSeq]
    [pcT_Enum : OpenAddress_v0.pcT_EnumClass pcT]
    (tblK : ℤ)
    (capL : ℤ)
    (hguard13 : tblK ≥ 1)
    (hguard14 : capL ≥ 0)
    (hguard15 : 2 * capL ≤ tblK) :
    ∀ (a : ℤ), 1 ≤ modK a tblK ∧ modK a tblK ≤ tblK := by
  intro a
  have h1 := Int.emod_nonneg a (by omega : tblK ≠ 0)
  have h2 := Int.emod_lt_of_pos a (by omega : 0 < tblK)
  unfold modK
  split <;> omega

@[chain_leaf]
theorem «assumptions».ab_nonneg
    (writer : Type)
    [inst : Inhabited writer]
    (intSeq : Type)
    [inst_1 : Inhabited intSeq]
    (pcT : Type)
    [inst_2 : Inhabited pcT]
    [fingerprints : TLA.TSeq ℤ intSeq]
    [pcT_Enum : OpenAddress_v0.pcT_EnumClass pcT] :
    ∀ (a : ℤ), 0 ≤ a → absI a = a := by
  intro a ha
  simp only [absI]
  rw [if_neg (by omega)]

@[chain_leaf]
theorem «assumptions».mn_lt
    (writer : Type)
    [inst : Inhabited writer]
    (intSeq : Type)
    [inst_1 : Inhabited intSeq]
    (pcT : Type)
    [inst_2 : Inhabited pcT]
    [fingerprints : TLA.TSeq ℤ intSeq]
    [pcT_Enum : OpenAddress_v0.pcT_EnumClass pcT] :
    ∀ (a b : ℤ), a < b → minI a b = a := by
  intro a b h
  simp only [minI]
  rw [if_pos h]

@[chain_leaf]
theorem «assumptions».mn_ge
    (writer : Type)
    [inst : Inhabited writer]
    (intSeq : Type)
    [inst_1 : Inhabited intSeq]
    (pcT : Type)
    [inst_2 : Inhabited pcT]
    [fingerprints : TLA.TSeq ℤ intSeq]
    [pcT_Enum : OpenAddress_v0.pcT_EnumClass pcT] :
    ∀ (a b : ℤ), ¬a < b → minI a b = b := by
  intro a b h
  simp only [minI]
  rw [if_neg h]

@[chain_leaf]
theorem «assumptions».rank_bounds
    (writer : Type)
    [inst : Inhabited writer]
    (intSeq : Type)
    [inst_1 : Inhabited intSeq]
    (pcT : Type)
    [inst_2 : Inhabited pcT]
    [fingerprints : TLA.TSeq ℤ intSeq]
    [pcT_Enum : OpenAddress_v0.pcT_EnumClass pcT]
    (seqSelect : intSeq → ℤ → ℤ → Bool → intSeq)
    (seqRank : intSeq → ℤ → ℤ → Bool → ℤ → ℤ)
    (hguard0 : ∀ (s : intSeq), 0 ≤ TLA.TSeq.len s)
    (hguard1 : TLA.TSeq.len (σ := intSeq) TLA.TSeq.empty = 0)
    (hguard2 : ∀ (s t : intSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s →
      TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
    (hguard3 : ∀ (s t : intSeq), TLA.TSeq.len (TLA.TSeq.concat s t) = TLA.TSeq.len s + TLA.TSeq.len t)
    (hguard4 : ∀ (s t : intSeq) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth (TLA.TSeq.concat s t) i =
      TLA.TSeq.nth s i)
    (hguard5 : ∀ (s t : intSeq) (i : ℤ), TLA.TSeq.len s < i → i ≤ TLA.TSeq.len s + TLA.TSeq.len t →
      TLA.TSeq.nth (TLA.TSeq.concat s t) i = TLA.TSeq.nth t (i - TLA.TSeq.len s))
    (hguard6 : ∀ (s : intSeq) (x : ℤ), TLA.TSeq.len (TLA.TSeq.append s x) = TLA.TSeq.len s + 1)
    (hguard7 : ∀ (s : intSeq) (x i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth (TLA.TSeq.append s x) i =
      TLA.TSeq.nth s i)
    (hguard8 : ∀ (s : intSeq) (x : ℤ), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len s + 1) = x)
    (hguard9 : ∀ (s : intSeq) (lo hi : ℤ) (bounded : Bool), seqRank s lo hi bounded 0 = 0)
    (hguard10 : ∀ (s : intSeq) (lo hi : ℤ) (bounded : Bool) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → seqRank s lo hi bounded i = seqRank s lo hi bounded (i - 1) + if lo < TLA.TSeq.nth s i ∧ (bounded = Bool.false ∨ TLA.TSeq.nth s i < hi) then 1 else 0)
    (hguard11 : ∀ (s : intSeq) (lo hi : ℤ) (bounded : Bool), TLA.TSeq.len (seqSelect s lo hi bounded) =
      seqRank s lo hi bounded (TLA.TSeq.len s))
    (hguard12 : ∀ (s : intSeq) (lo hi : ℤ) (bounded : Bool) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → lo <
      TLA.TSeq.nth s i → bounded = Bool.false ∨ TLA.TSeq.nth s i < hi → TLA.TSeq.nth (seqSelect s lo hi
      bounded) (seqRank s lo hi bounded i) = TLA.TSeq.nth s i) :
    ∀ (s : intSeq) (lo hi : ℤ) (bounded : Bool) (i : ℤ), 0 ≤ i → i ≤ TLA.TSeq.len s → 0 ≤ seqRank s lo hi
      bounded i ∧ seqRank s lo hi bounded i ≤ i := by
  intro s lo hi b i hi0 hil
  have key : ∀ n : ℕ, (n:ℤ) ≤ TLA.TSeq.len s → 0 ≤ seqRank s lo hi b (n:ℤ) ∧ seqRank s lo hi b (n:ℤ) ≤ (n:ℤ) := by
    intro n
    induction n with
    | zero =>
      intro _
      have := hguard9 s lo hi b
      simp [this]
    | succ k ih =>
      intro h
      have h1 := ih (by push_cast at h; omega)
      have h2 := hguard10 s lo hi b ((k+1:ℕ):ℤ) (by push_cast; omega) h
      have e : (((k+1:ℕ):ℤ) - 1) = (k:ℤ) := by push_cast; omega
      rw [e] at h2
      push_cast at h2 ⊢
      split at h2 <;> omega
  have := key i.toNat (by omega)
  have e : ((i.toNat : ℕ) : ℤ) = i := by omega
  rw [e] at this
  exact this

@[chain_leaf]
theorem «assumptions».rank_mono
    (writer : Type)
    [inst : Inhabited writer]
    (intSeq : Type)
    [inst_1 : Inhabited intSeq]
    (pcT : Type)
    [inst_2 : Inhabited pcT]
    [fingerprints : TLA.TSeq ℤ intSeq]
    [pcT_Enum : OpenAddress_v0.pcT_EnumClass pcT]
    (seqSelect : intSeq → ℤ → ℤ → Bool → intSeq)
    (seqRank : intSeq → ℤ → ℤ → Bool → ℤ → ℤ)
    (hguard0 : ∀ (s : intSeq), 0 ≤ TLA.TSeq.len s)
    (hguard1 : TLA.TSeq.len (σ := intSeq) TLA.TSeq.empty = 0)
    (hguard2 : ∀ (s t : intSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s →
      TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
    (hguard3 : ∀ (s t : intSeq), TLA.TSeq.len (TLA.TSeq.concat s t) = TLA.TSeq.len s + TLA.TSeq.len t)
    (hguard4 : ∀ (s t : intSeq) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth (TLA.TSeq.concat s t) i =
      TLA.TSeq.nth s i)
    (hguard5 : ∀ (s t : intSeq) (i : ℤ), TLA.TSeq.len s < i → i ≤ TLA.TSeq.len s + TLA.TSeq.len t →
      TLA.TSeq.nth (TLA.TSeq.concat s t) i = TLA.TSeq.nth t (i - TLA.TSeq.len s))
    (hguard6 : ∀ (s : intSeq) (x : ℤ), TLA.TSeq.len (TLA.TSeq.append s x) = TLA.TSeq.len s + 1)
    (hguard7 : ∀ (s : intSeq) (x i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth (TLA.TSeq.append s x) i =
      TLA.TSeq.nth s i)
    (hguard8 : ∀ (s : intSeq) (x : ℤ), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len s + 1) = x)
    (hguard9 : ∀ (s : intSeq) (lo hi : ℤ) (bounded : Bool), seqRank s lo hi bounded 0 = 0)
    (hguard10 : ∀ (s : intSeq) (lo hi : ℤ) (bounded : Bool) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → seqRank s lo hi bounded i = seqRank s lo hi bounded (i - 1) + if lo < TLA.TSeq.nth s i ∧ (bounded = Bool.false ∨ TLA.TSeq.nth s i < hi) then 1 else 0)
    (hguard11 : ∀ (s : intSeq) (lo hi : ℤ) (bounded : Bool), TLA.TSeq.len (seqSelect s lo hi bounded) =
      seqRank s lo hi bounded (TLA.TSeq.len s))
    (hguard12 : ∀ (s : intSeq) (lo hi : ℤ) (bounded : Bool) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → lo <
      TLA.TSeq.nth s i → bounded = Bool.false ∨ TLA.TSeq.nth s i < hi → TLA.TSeq.nth (seqSelect s lo hi
      bounded) (seqRank s lo hi bounded i) = TLA.TSeq.nth s i) :
    ∀ (s : intSeq) (lo hi : ℤ) (bounded : Bool) (i j : ℤ), 0 ≤ i → i ≤ j → j ≤ TLA.TSeq.len s → seqRank s lo
      hi bounded i ≤ seqRank s lo hi bounded j := by
  intro s lo hi b i j hi0 hij hjl
  have key : ∀ d : ℕ, ∀ k : ℤ, 0 ≤ k → k + (d:ℤ) ≤ TLA.TSeq.len s → seqRank s lo hi b k ≤ seqRank s lo hi b (k + (d:ℤ)) := by
    intro d
    induction d with
    | zero => intro k _ _; simp
    | succ d ih =>
      intro k hk h
      have h1 := ih k hk (by push_cast at h; omega)
      have h2 := hguard10 s lo hi b (k + ((d+1:ℕ):ℤ)) (by push_cast; omega) h
      have e : (k + ((d+1:ℕ):ℤ) - 1) = k + (d:ℤ) := by push_cast; omega
      rw [e] at h2
      split at h2 <;> omega
  have := key (j - i).toNat i hi0 (by omega)
  have e : i + (((j - i).toNat : ℕ) : ℤ) = j := by omega
  rw [e] at this
  exact this

@[chain_leaf]
theorem «assumptions».md_id
    (writer : Type)
    [inst : Inhabited writer]
    (intSeq : Type)
    [inst_1 : Inhabited intSeq]
    (pcT : Type)
    [inst_2 : Inhabited pcT]
    [fingerprints : TLA.TSeq ℤ intSeq]
    [pcT_Enum : OpenAddress_v0.pcT_EnumClass pcT]
    (tblK : ℤ)
    (capL : ℤ)
    (hguard13 : tblK ≥ 1)
    (hguard14 : capL ≥ 0)
    (hguard15 : 2 * capL ≤ tblK) :
    ∀ (a : ℤ), 1 ≤ a → a ≤ tblK → modK a tblK = a := by
  intro a ha1 ha2
  unfold modK
  by_cases hlt : a < tblK
  · have := Int.emod_eq_of_lt (a := a) (b := tblK) (by omega) hlt
    split <;> omega
  · have : a = tblK := by omega
    subst this
    simp

@[chain_leaf]
theorem «assumptions».select_source
    (writer : Type)
    [inst : Inhabited writer]
    (intSeq : Type)
    [inst_1 : Inhabited intSeq]
    (pcT : Type)
    [inst_2 : Inhabited pcT]
    [fingerprints : TLA.TSeq ℤ intSeq]
    [pcT_Enum : OpenAddress_v0.pcT_EnumClass pcT]
    (seqSelect : intSeq → ℤ → ℤ → Bool → intSeq)
    (seqRank : intSeq → ℤ → ℤ → Bool → ℤ → ℤ)
    (hguard0 : ∀ (s : intSeq), 0 ≤ TLA.TSeq.len s)
    (hguard1 : TLA.TSeq.len (σ := intSeq) TLA.TSeq.empty = 0)
    (hguard2 : ∀ (s t : intSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s →
      TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
    (hguard3 : ∀ (s t : intSeq), TLA.TSeq.len (TLA.TSeq.concat s t) = TLA.TSeq.len s + TLA.TSeq.len t)
    (hguard4 : ∀ (s t : intSeq) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth (TLA.TSeq.concat s t) i =
      TLA.TSeq.nth s i)
    (hguard5 : ∀ (s t : intSeq) (i : ℤ), TLA.TSeq.len s < i → i ≤ TLA.TSeq.len s + TLA.TSeq.len t →
      TLA.TSeq.nth (TLA.TSeq.concat s t) i = TLA.TSeq.nth t (i - TLA.TSeq.len s))
    (hguard6 : ∀ (s : intSeq) (x : ℤ), TLA.TSeq.len (TLA.TSeq.append s x) = TLA.TSeq.len s + 1)
    (hguard7 : ∀ (s : intSeq) (x i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth (TLA.TSeq.append s x) i =
      TLA.TSeq.nth s i)
    (hguard8 : ∀ (s : intSeq) (x : ℤ), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len s + 1) = x)
    (hguard9 : ∀ (s : intSeq) (lo hi : ℤ) (bounded : Bool), seqRank s lo hi bounded 0 = 0)
    (hguard10 : ∀ (s : intSeq) (lo hi : ℤ) (bounded : Bool) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → seqRank s lo hi bounded i = seqRank s lo hi bounded (i - 1) + if lo < TLA.TSeq.nth s i ∧ (bounded = Bool.false ∨ TLA.TSeq.nth s i < hi) then 1 else 0)
    (hguard11 : ∀ (s : intSeq) (lo hi : ℤ) (bounded : Bool), TLA.TSeq.len (seqSelect s lo hi bounded) =
      seqRank s lo hi bounded (TLA.TSeq.len s))
    (hguard12 : ∀ (s : intSeq) (lo hi : ℤ) (bounded : Bool) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → lo <
      TLA.TSeq.nth s i → bounded = Bool.false ∨ TLA.TSeq.nth s i < hi → TLA.TSeq.nth (seqSelect s lo hi
      bounded) (seqRank s lo hi bounded i) = TLA.TSeq.nth s i) :
    ∀ (s : intSeq) (lo hi : ℤ) (bounded : Bool) (j : ℤ), 1 ≤ j → j ≤ TLA.TSeq.len (seqSelect s lo hi bounded)
      → ∃ i, 1 ≤ i ∧ i ≤ TLA.TSeq.len s ∧ seqRank s lo hi bounded i = j ∧ TLA.TSeq.nth (seqSelect s lo hi
      bounded) j = TLA.TSeq.nth s i ∧ lo < TLA.TSeq.nth s i ∧ (bounded = Bool.false ∨ TLA.TSeq.nth s i < hi) := by
  intro s lo hi b j hj1 hjl
  have hlen := hguard11 s lo hi b
  have hex : ∃ n : ℕ, (n:ℤ) ≤ TLA.TSeq.len s ∧ j ≤ seqRank s lo hi b (n:ℤ) := by
    refine ⟨(TLA.TSeq.len s).toNat, ?_, ?_⟩
    · have := hguard0 s; omega
    · have e : (((TLA.TSeq.len s).toNat : ℕ) : ℤ) = TLA.TSeq.len s := by have := hguard0 s; omega
      rw [e]; omega
  classical
  obtain ⟨hm1, hm2⟩ := Nat.find_spec hex
  have hmin := fun k (hk : k < Nat.find hex) => Nat.find_min hex hk
  generalize Nat.find hex = m at hm1 hm2 hmin
  cases m with
  | zero =>
    have := hguard9 s lo hi b
    simp at hm2
    omega
  | succ k =>
    have hk := hmin k (by omega)
    push_cast at hm1 hm2
    have hk' : seqRank s lo hi b (k:ℤ) < j := by
      by_contra hc
      exact hk ⟨by omega, by omega⟩
    have h2 := hguard10 s lo hi b ((k:ℤ)+1) (by omega) hm1
    have e : ((k:ℤ) + 1 - 1) = (k:ℤ) := by omega
    rw [e] at h2
    by_cases hc : lo < TLA.TSeq.nth s ((k:ℤ)+1) ∧ (b = false ∨ TLA.TSeq.nth s ((k:ℤ)+1) < hi)
    · rw [if_pos hc] at h2
      have hr : seqRank s lo hi b ((k:ℤ)+1) = j := by omega
      refine ⟨(k:ℤ)+1, by omega, hm1, hr, ?_, hc.1, hc.2⟩
      rw [← hr]
      exact hguard12 s lo hi b ((k:ℤ)+1) (by omega) hm1 hc.1 hc.2
    · rw [if_neg hc] at h2
      omega

@[chain_leaf]
theorem «assumptions».homes_mono
    (writer : Type)
    [inst : Inhabited writer]
    (intSeq : Type)
    [inst_1 : Inhabited intSeq]
    (pcT : Type)
    [inst_2 : Inhabited pcT]
    [fingerprints : TLA.TSeq ℤ intSeq]
    [pcT_Enum : OpenAddress_v0.pcT_EnumClass pcT]
    (tblK : ℤ)
    (capL : ℤ)
    (minFp : ℤ)
    (maxFp : ℤ)
    (inFps : ℤ → Bool)
    (hguard13 : tblK ≥ 1)
    (hguard14 : capL ≥ 0)
    (hguard15 : 2 * capL ≤ tblK)
    (hguard16 : ∀ (x : ℤ), inFps x = Bool.true → x ≥ 1)
    (hguard17 : ∃ x y, x ≠ y ∧ inFps x = Bool.true ∧ inFps y = Bool.true)
    (hguard18 : inFps minFp = Bool.true)
    (hguard19 : ∀ (x : ℤ), inFps x = Bool.true → minFp ≤ x)
    (hguard20 : inFps maxFp = Bool.true)
    (hguard21 : ∀ (x : ℤ), inFps x = Bool.true → x ≤ maxFp) :
    (tblK - 1) / (maxFp - minFp) ≤ 1 → ∀ (x y : ℤ), inFps x = Bool.true → inFps y = Bool.true → x ≤ y → idxOf
      tblK minFp maxFp x 0 ≤ idxOf tblK minFp maxFp y 0 := by
  intro hf x y hx hy hxy
  have h1 := hguard19 x hx
  have h2 := hguard21 x hx
  have h3 := hguard19 y hy
  have h4 := hguard21 y hy
  obtain ⟨a, b, hab, ha, hb⟩ := hguard17
  have h5 := hguard19 a ha
  have h6 := hguard21 a ha
  have h7 := hguard19 b hb
  have h8 := hguard21 b hb
  have hD : 0 < maxFp - minFp := by omega
  have hf0 : 0 ≤ (tblK - 1) / (maxFp - minFp) := Int.ediv_nonneg (by omega) (by omega)
  have hcase : (tblK - 1) / (maxFp - minFp) = 0 ∨ (tblK - 1) / (maxFp - minFp) = 1 := by omega
  have hmodid : ∀ r : Int, 1 ≤ r → r ≤ tblK → modK r tblK = r := by
    intro r hr1 hr2
    unfold modK
    by_cases hlt : r < tblK
    · rw [Int.emod_eq_of_lt (by omega) hlt]
      rw [if_neg (by omega)]
    · have : r = tblK := by omega
      subst this
      simp
  have hmod0 : modK 0 tblK = tblK := by
    unfold modK
    simp
  unfold idxOf
  rcases hcase with h0 | h0
  · rw [h0]
    simp only [zero_mul, zero_add]
    rw [hmod0]
  · have hK : 1 * (maxFp - minFp) ≤ tblK - 1 := (Int.le_ediv_iff_mul_le hD).mp (by omega)
    rw [h0]
    simp only [one_mul]
    rw [hmodid _ (by omega) (by omega), hmodid _ (by omega) (by omega)]
    omega

@[chain_leaf]
theorem «assumptions».md_hi
    (writer : Type)
    [inst : Inhabited writer]
    (intSeq : Type)
    [inst_1 : Inhabited intSeq]
    (pcT : Type)
    [inst_2 : Inhabited pcT]
    [fingerprints : TLA.TSeq ℤ intSeq]
    [pcT_Enum : OpenAddress_v0.pcT_EnumClass pcT]
    (tblK : ℤ)
    (capL : ℤ)
    (hguard13 : tblK ≥ 1)
    (hguard14 : capL ≥ 0)
    (hguard15 : 2 * capL ≤ tblK) :
    ∀ (a : ℤ), tblK < a → a ≤ tblK + tblK → modK a tblK = a - tblK := by
  intro a ha1 ha2
  have e : (a - tblK + tblK) % tblK = (a - tblK) % tblK := Int.add_emod_right _ _
  have e2 : a - tblK + tblK = a := by omega
  rw [e2] at e
  unfold modK
  by_cases hlt : a - tblK < tblK
  · have := Int.emod_eq_of_lt (a := a - tblK) (b := tblK) (by omega) hlt
    split <;> omega
  · have h3 : a - tblK = tblK := by omega
    rw [h3] at e
    simp at e
    split <;> omega

@[chain_leaf]
theorem «assumptions».md_lo
    (writer : Type)
    [inst : Inhabited writer]
    (intSeq : Type)
    [inst_1 : Inhabited intSeq]
    (pcT : Type)
    [inst_2 : Inhabited pcT]
    [fingerprints : TLA.TSeq ℤ intSeq]
    [pcT_Enum : OpenAddress_v0.pcT_EnumClass pcT]
    (tblK : ℤ)
    (capL : ℤ)
    (hguard13 : tblK ≥ 1)
    (hguard14 : capL ≥ 0)
    (hguard15 : 2 * capL ≤ tblK) :
    ∀ (a : ℤ), 0 - tblK < a → a ≤ 0 → modK a tblK = a + tblK := by
  intro a ha1 ha2
  have e : (a + tblK) % tblK = a % tblK := Int.add_emod_right _ _
  unfold modK
  by_cases hlt : a < 0
  · have h3 := Int.emod_eq_of_lt (a := a + tblK) (b := tblK) (by omega) (by omega)
    split <;> omega
  · have h0 : a = 0 := by omega
    subst h0
    simp

@[chain_leaf]
theorem «assumptions».hm_range
    (writer : Type)
    [inst : Inhabited writer]
    (intSeq : Type)
    [inst_1 : Inhabited intSeq]
    (pcT : Type)
    [inst_2 : Inhabited pcT]
    [fingerprints : TLA.TSeq ℤ intSeq]
    [pcT_Enum : OpenAddress_v0.pcT_EnumClass pcT]
    (tblK : ℤ)
    (capL : ℤ)
    (minFp : ℤ)
    (maxFp : ℤ)
    (inFps : ℤ → Bool)
    (hguard13 : tblK ≥ 1)
    (hguard14 : capL ≥ 0)
    (hguard15 : 2 * capL ≤ tblK)
    (hguard16 : ∀ (x : ℤ), inFps x = Bool.true → x ≥ 1)
    (hguard17 : ∃ x y, x ≠ y ∧ inFps x = Bool.true ∧ inFps y = Bool.true)
    (hguard18 : inFps minFp = Bool.true)
    (hguard19 : ∀ (x : ℤ), inFps x = Bool.true → minFp ≤ x)
    (hguard20 : inFps maxFp = Bool.true)
    (hguard21 : ∀ (x : ℤ), inFps x = Bool.true → x ≤ maxFp) :
    ∀ (x : ℤ), 1 ≤ idxOf tblK minFp maxFp x 0 ∧ idxOf tblK minFp maxFp x 0 ≤ tblK := by
  intro x
  unfold idxOf modK
  have h2 := Int.emod_lt_of_pos (((tblK - 1) / (maxFp - minFp)) * (x - minFp + 1) + 0) (by omega : 0 < tblK)
  have h1 := Int.emod_nonneg (((tblK - 1) / (maxFp - minFp)) * (x - minFp + 1) + 0) (by omega : tblK ≠ 0)
  split <;> omega

@[chain_leaf]
theorem «assumptions».probe_hm
    (writer : Type)
    [inst : Inhabited writer]
    (intSeq : Type)
    [inst_1 : Inhabited intSeq]
    (pcT : Type)
    [inst_2 : Inhabited pcT]
    [fingerprints : TLA.TSeq ℤ intSeq]
    [pcT_Enum : OpenAddress_v0.pcT_EnumClass pcT]
    (tblK : ℤ)
    (capL : ℤ)
    (minFp : ℤ)
    (maxFp : ℤ)
    (inFps : ℤ → Bool)
    (hguard13 : tblK ≥ 1)
    (hguard14 : capL ≥ 0)
    (hguard15 : 2 * capL ≤ tblK)
    (hguard16 : ∀ (x : ℤ), inFps x = Bool.true → x ≥ 1)
    (hguard17 : ∃ x y, x ≠ y ∧ inFps x = Bool.true ∧ inFps y = Bool.true)
    (hguard18 : inFps minFp = Bool.true)
    (hguard19 : ∀ (x : ℤ), inFps x = Bool.true → minFp ≤ x)
    (hguard20 : inFps maxFp = Bool.true)
    (hguard21 : ∀ (x : ℤ), inFps x = Bool.true → x ≤ maxFp) :
    ∀ (x i : ℤ), idxOf tblK minFp maxFp x i = modK (idxOf tblK minFp maxFp x 0 + i) tblK := by
  intro x i
  have key : ∀ r : ℤ, (modK r tblK) % tblK = r % tblK := by
    intro r
    unfold modK
    split
    · rename_i hz
      rw [Int.emod_self, hz]
    · exact Int.emod_emod_of_dvd r (Int.dvd_refl _) |>.trans rfl
  have key2 : ∀ r i : ℤ, (modK r tblK + i) % tblK = (r + i) % tblK := by
    intro r i
    rw [Int.add_emod, key r, ← Int.add_emod]
  have e0 : idxOf tblK minFp maxFp x 0 = modK (((tblK - 1) / (maxFp - minFp)) * (x - minFp + 1) + 0) tblK := rfl
  have e1 : idxOf tblK minFp maxFp x i = modK (((tblK - 1) / (maxFp - minFp)) * (x - minFp + 1) + i) tblK := rfl
  rw [e1, e0]
  have k3 := key2 (((tblK - 1) / (maxFp - minFp)) * (x - minFp + 1) + 0) i
  have e3 : (((tblK - 1) / (maxFp - minFp)) * (x - minFp + 1) + 0 + i) = (((tblK - 1) / (maxFp - minFp)) * (x - minFp + 1) + i) := by omega
  rw [e3] at k3
  generalize modK (((tblK - 1) / (maxFp - minFp)) * (x - minFp + 1) + 0) tblK = m at k3 ⊢
  generalize (((tblK - 1) / (maxFp - minFp)) * (x - minFp + 1) + i) = z at k3 ⊢
  unfold modK
  rw [k3]

@[chain_leaf]
theorem «assumptions».wrp_def
    (writer : Type)
    [inst : Inhabited writer]
    (intSeq : Type)
    [inst_1 : Inhabited intSeq]
    (pcT : Type)
    [inst_2 : Inhabited pcT]
    [fingerprints : TLA.TSeq ℤ intSeq]
    [pcT_Enum : OpenAddress_v0.pcT_EnumClass pcT]
    (tblK : ℤ)
    (capL : ℤ)
    (minFp : ℤ)
    (maxFp : ℤ)
    (inFps : ℤ → Bool)
    (hguard13 : tblK ≥ 1)
    (hguard14 : capL ≥ 0)
    (hguard15 : 2 * capL ≤ tblK)
    (hguard16 : ∀ (x : ℤ), inFps x = Bool.true → x ≥ 1)
    (hguard17 : ∃ x y, x ≠ y ∧ inFps x = Bool.true ∧ inFps y = Bool.true)
    (hguard18 : inFps minFp = Bool.true)
    (hguard19 : ∀ (x : ℤ), inFps x = Bool.true → minFp ≤ x)
    (hguard20 : inFps maxFp = Bool.true)
    (hguard21 : ∀ (x : ℤ), inFps x = Bool.true → x ≤ maxFp) :
    ∀ (x p : ℤ), wrappedAt tblK minFp maxFp x p = Bool.true ↔ modK p tblK < idxOf tblK minFp maxFp x 0 := by
  intro x p
  unfold wrappedAt
  split <;> rename_i h <;> simp [h]

@[chain_leaf]
theorem «assumptions».homes_inj
    (writer : Type)
    [inst : Inhabited writer]
    (intSeq : Type)
    [inst_1 : Inhabited intSeq]
    (pcT : Type)
    [inst_2 : Inhabited pcT]
    [fingerprints : TLA.TSeq ℤ intSeq]
    [pcT_Enum : OpenAddress_v0.pcT_EnumClass pcT]
    (tblK : ℤ)
    (capL : ℤ)
    (minFp : ℤ)
    (maxFp : ℤ)
    (inFps : ℤ → Bool)
    (hguard13 : tblK ≥ 1)
    (hguard14 : capL ≥ 0)
    (hguard15 : 2 * capL ≤ tblK)
    (hguard16 : ∀ (x : ℤ), inFps x = Bool.true → x ≥ 1)
    (hguard17 : ∃ x y, x ≠ y ∧ inFps x = Bool.true ∧ inFps y = Bool.true)
    (hguard18 : inFps minFp = Bool.true)
    (hguard19 : ∀ (x : ℤ), inFps x = Bool.true → minFp ≤ x)
    (hguard20 : inFps maxFp = Bool.true)
    (hguard21 : ∀ (x : ℤ), inFps x = Bool.true → x ≤ maxFp) :
    Decidable.decide ((tblK - 1) / (maxFp - minFp) ≤ 1) = Bool.false → ∀ (x y : ℤ), inFps x = Bool.true →
      inFps y = Bool.true → idxOf tblK minFp maxFp x 0 = idxOf tblK minFp maxFp y 0 → x = y := by
  intro hdec x y hx hy hxy
  have h1 := hguard19 x hx
  have h2 := hguard21 x hx
  have h3 := hguard19 y hy
  have h4 := hguard21 y hy
  obtain ⟨a, b, hab, ha, hb⟩ := hguard17
  have h5 := hguard19 a ha
  have h6 := hguard21 a ha
  have h7 := hguard19 b hb
  have h8 := hguard21 b hb
  have hD : 0 < maxFp - minFp := by omega
  have hf2 : 2 ≤ (tblK - 1) / (maxFp - minFp) := by
    have : ¬ ((tblK - 1) / (maxFp - minFp) ≤ 1) := by
      intro h
      rw [decide_eq_true h] at hdec
      exact Bool.noConfusion hdec
    omega
  have hfD : (tblK - 1) / (maxFp - minFp) * (maxFp - minFp) ≤ tblK - 1 := Int.ediv_mul_le _ (by omega)
  have hmodeq : ∀ r s : Int, modK r tblK = modK s tblK → r % tblK = s % tblK := by
    intro r s h
    unfold modK at h
    have hr := Int.emod_nonneg r (show tblK ≠ 0 by omega)
    have hr' := Int.emod_lt_of_pos r (show 0 < tblK by omega)
    have hs := Int.emod_nonneg s (show tblK ≠ 0 by omega)
    have hs' := Int.emod_lt_of_pos s (show 0 < tblK by omega)
    split_ifs at h <;> omega
  unfold idxOf at hxy
  have hm := hmodeq _ _ hxy
  generalize (tblK - 1) / (maxFp - minFp) = f at hf2 hfD hm
  have key : ∀ p q : Int, minFp ≤ q → q < p → p ≤ maxFp →
      (f * (p - minFp + 1) + 0) % tblK = (f * (q - minFp + 1) + 0) % tblK → False := by
    intro p q hq hqp hp hmm
    have hd : tblK ∣ (f * (p - minFp + 1) + 0) - (f * (q - minFp + 1) + 0) :=
      Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).mp hmm)
    have e : (f * (p - minFp + 1) + 0) - (f * (q - minFp + 1) + 0) = f * (p - q) := by
      rw [Int.add_zero, Int.add_zero, ← Int.mul_sub]
      congr 1
      omega
    rw [e] at hd
    have hpos : 0 < f * (p - q) := Int.mul_pos (by omega) (by omega)
    have h9 := Int.le_of_dvd hpos hd
    have h10 : f * (p - q) ≤ f * (maxFp - minFp) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  by_contra hne
  rcases Int.lt_or_gt_of_ne hne with hlt | hgt
  · exact key y x h1 hlt h4 hm.symm
  · exact key x y h3 hgt h2 hm
end Step_1
open Step_1

set_option chain.relativeProofNames true in
#chain_step AbstractArith : OpenAddress_v0 => OpenAddress_v1
  preserve [CompleteAsSafety, Consistent, Contains, Duplicates, Sorted] from [CompleteAsSafety, Consistent, Contains, Duplicates, Sorted]
  kind abstract_type
  state_map s => {
      tableVal := s.tableVal,
      tableEmpty := s.tableEmpty,
      external := s.external,
      newexternal := s.newexternal,
      evict := s.evict,
      waitCnt := s.waitCnt,
      history := s.history,
      pcOf := s.pcOf,
      stackFull := s.stackFull,
      savedEi := s.savedEi,
      savedEj := s.savedEj,
      savedLo := s.savedLo,
      savedLoEmpty := s.savedLoEmpty,
      ei := s.ei,
      ej := s.ej,
      lo := s.lo,
      loEmpty := s.loEmpty,
      fpOf := s.fpOf,
      idxOfW := s.idxOfW,
      idxEmpty := s.idxEmpty,
      resultOf := s.resultOf,
      expectedOf := s.expectedOf,
      expectedEmpty := s.expectedEmpty }
  theory_map th => {
      seqSelect := th.seqSelect,
      seqRank := th.seqRank,
      tblK := th.tblK,
      capL := th.capL,
      minFp := th.minFp,
      maxFp := th.maxFp,
      cardWriter := th.cardWriter,
      cardReader := th.cardReader,
      writerIdx := th.writerIdx,
      inFps := th.inFps,
      hm := fun x => idxOf th.tblK th.minFp th.maxFp x 0,
      probe := fun x i => idxOf th.tblK th.minFp th.maxFp x i,
      md := fun a => modK a th.tblK,
      wrp := fun x p => wrappedAt th.tblK th.minFp th.maxFp x p,
      ab := fun a => absI a,
      mn := fun a b => minI a b,
      monoHomes := decide ((th.tblK - 1) / (th.maxFp - th.minFp) ≤ 1) }
  action_map
    PickDone w => PickDone w
    PickChoose w => PickChoose w
    Put w => Put w
    WaitEv w => WaitEv w
    EndWEv w => EndWEv w
    ChkSnc w => ChkSnc w
    Cntns w => Cntns w
    OnSnc w => OnSnc w
    Insrt w => Insrt w
    IsMth w => IsMth w
    Cas w => Cas w
    TryEv w => TryEv w
    WaitIns w => WaitIns w
    EndEv w => EndEv w
    StrIns w => StrIns w
    NestedIns w => NestedIns w
    SetCell w => SetCell w
    Flush w => Flush w
    Rtrn w => Rtrn w

end
