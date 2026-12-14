import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.«TLAPS-Bench».proofs.«cahills-serializable-snapshot-isolation-chain».V3
import results.«TLAPS-Bench».proofs.«cahills-serializable-snapshot-isolation-chain».V4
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
set_option chain.leafSeconds 480
set_option chain.nativeSeconds 180

namespace Step_4
theorem rk_ind (P : ℤ → Prop) (i : ℤ) (h0 : P i) (hs : ∀ j, i ≤ j → P j → P (j+1)) :
    ∀ j, i ≤ j → P j := by
  have key : ∀ d : ℕ, P (i + d) := by
    intro d
    induction d with
    | zero => simpa using h0
    | succ d ih =>
      have h := hs (i + d) (by omega) ih
      have e : i + ((d+1 : ℕ) : ℤ) = i + d + 1 := by omega
      rw [e]; exact h
  intro j hj
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - i by omega)
  have e : j = i + d := by omega
  rw [e]; exact key d

theorem rk_step (rank : ℤ → ℤ) (keep : ℤ → Prop) (n : ℤ)
    (hk : ∀ i, 1 ≤ i → i ≤ n → keep i → rank i = rank (i - 1) + 1)
    (hs : ∀ i, 1 ≤ i → i ≤ n → ¬ keep i → rank i = rank (i - 1)) :
    ∀ j, 1 ≤ j → j ≤ n → rank (j - 1) ≤ rank j ∧ (keep j → rank (j - 1) < rank j) := by
  intro j h1 h2
  by_cases h : keep j
  · have := hk j h1 h2 h
    exact ⟨by omega, fun _ => by omega⟩
  · have := hs j h1 h2 h
    exact ⟨by omega, fun h' => absurd h' h⟩

theorem rk_mono (rank : ℤ → ℤ) (keep : ℤ → Prop) (n : ℤ)
    (hk : ∀ i, 1 ≤ i → i ≤ n → keep i → rank i = rank (i - 1) + 1)
    (hs : ∀ i, 1 ≤ i → i ≤ n → ¬ keep i → rank i = rank (i - 1)) :
    ∀ i j, 0 ≤ i → i ≤ j → j ≤ n → rank i ≤ rank j := by
  intro i j hi hij
  refine rk_ind (fun j => j ≤ n → rank i ≤ rank j) i (fun _ => le_refl _) ?_ j hij
  intro j hij ih hjn
  have h1 := (rk_step rank keep n hk hs (j+1) (by omega) hjn).1
  rw [show j + 1 - 1 = j by omega] at h1
  have := ih (by omega)
  omega

theorem rk_strict (rank : ℤ → ℤ) (keep : ℤ → Prop) (n : ℤ)
    (hk : ∀ i, 1 ≤ i → i ≤ n → keep i → rank i = rank (i - 1) + 1)
    (hs : ∀ i, 1 ≤ i → i ≤ n → ¬ keep i → rank i = rank (i - 1)) :
    ∀ i j, 0 ≤ i → i < j → j ≤ n → keep j → rank i < rank j := by
  intro i j hi hij hjn hkj
  have h1 := (rk_step rank keep n hk hs j (by omega) hjn).2 hkj
  have h2 := rk_mono rank keep n hk hs i (j - 1) hi (by omega) (by omega)
  omega

theorem rk_nonneg (rank : ℤ → ℤ) (keep : ℤ → Prop) (n : ℤ) (h0 : rank 0 = 0)
    (hk : ∀ i, 1 ≤ i → i ≤ n → keep i → rank i = rank (i - 1) + 1)
    (hs : ∀ i, 1 ≤ i → i ≤ n → ¬ keep i → rank i = rank (i - 1)) :
    ∀ i, 0 ≤ i → i ≤ n → 0 ≤ rank i := by
  intro i hi hin
  have := rk_mono rank keep n hk hs 0 i (le_refl _) hi hin
  omega

theorem rk_surj (rank : ℤ → ℤ) (keep : ℤ → Prop) (n : ℤ) (hn : 0 ≤ n) (h0 : rank 0 = 0)
    (hk : ∀ i, 1 ≤ i → i ≤ n → keep i → rank i = rank (i - 1) + 1)
    (hs : ∀ i, 1 ≤ i → i ≤ n → ¬ keep i → rank i = rank (i - 1)) :
    ∀ m, 1 ≤ m → m ≤ rank n → ∃ i, 1 ≤ i ∧ i ≤ n ∧ keep i ∧ rank i = m := by
  have key : ∀ j, 0 ≤ j → (j ≤ n → ∀ m, 1 ≤ m → m ≤ rank j →
      ∃ i, 1 ≤ i ∧ i ≤ n ∧ keep i ∧ rank i = m) := by
    refine rk_ind _ 0 ?_ ?_
    · intro _ m hm hm2; omega
    · intro j hj ih hjn m hm hm2
      by_cases h : keep (j + 1)
      · have h1 := hk (j+1) (by omega) hjn h
        rw [show j + 1 - 1 = j by omega] at h1
        by_cases hm3 : m ≤ rank j
        · exact ih (by omega) m hm hm3
        · exact ⟨j+1, by omega, hjn, h, by omega⟩
      · have h1 := hs (j+1) (by omega) hjn h
        rw [show j + 1 - 1 = j by omega] at h1
        exact ih (by omega) m hm (by omega)
  intro m hm hm2
  exact key n hn (le_refl _) m hm hm2

#chain_prove "Read/2/field.abd" by
  chain_prepare

#chain_prove "Read/2/field.bt" by
  chain_prepare

#chain_prove "Read/2/field.clk" by
  chain_prepare

#chain_prove "StartWriteMayBlock/5/field.abd" by
  chain_prepare

#chain_prove "Read/2/field.ct" by
  chain_prepare

#chain_prove "StartWriteMayBlock/5/field.bt" by
  chain_prepare

#chain_prove "Read/2/field.holdingSIREADlocks" by
  chain_prepare

#chain_prove "StartWriteMayBlock/5/field.history" by
  chain_prepare

#chain_prove "Read/2/field.outConflict" by
  chain_prepare

#chain_prove "Read/2/field.rd" by
  chain_prepare

#chain_prove "Read/2/field.wt" by
  chain_prepare

#chain_prove "StartWriteMayBlock/5/field.clk" by
  chain_prepare

#chain_prove "StartWriteMayBlock/5/field.ct" by
  chain_prepare

#chain_prove "StartWriteMayBlock/5/field.holdingSIREADlocks" by
  chain_prepare

#chain_prove "StartWriteMayBlock/5/field.inConflict" by
  chain_prepare

#chain_prove "StartWriteMayBlock/5/field.locks" by
  chain_prepare

#chain_prove "StartWriteMayBlock/5/field.rd" by
  chain_prepare

#chain_prove "StartWriteMayBlock/5/field.waits" by
  chain_prepare

#chain_prove "StartWriteMayBlock/5/field.wt" by
  chain_prepare

#chain_prove "StartWriteMayBlock/6/field.abd" by
  chain_prepare

#chain_prove "StartWriteMayBlock/6/field.bt" by
  chain_prepare

#chain_prove "StartWriteMayBlock/6/field.clk" by
  chain_prepare

#chain_prove "StartWriteMayBlock/6/field.ct" by
  chain_prepare

#chain_prove "StartWriteMayBlock/6/field.history" by
  chain_prepare

#chain_prove "StartWriteMayBlock/6/field.holdingSIREADlocks" by
  chain_prepare

#chain_prove "StartWriteMayBlock/6/field.inConflict" by
  chain_prepare

#chain_prove "StartWriteMayBlock/6/field.locks" by
  chain_prepare

#chain_prove "StartWriteMayBlock/6/field.outConflict" by
  chain_prepare

#chain_prove "StartWriteMayBlock/6/field.rd" by
  chain_prepare

#chain_prove "StartWriteMayBlock/6/field.waits" by
  chain_prepare

#chain_prove "StartWriteMayBlock/6/field.wt" by
  chain_prepare

#chain_prove "StartWriteMayBlock/6/guard.0" by
  chain_prepare
  obtain ⟨i, h1, h2, h3⟩ := (active_or_finalized history t).1 hguard0
  have := cp_pos_began i h1 (by omega)
  rw [h3] at this
  exact this

#chain_prove "StartWriteMayBlock/6/guard.1" by
  chain_prepare
  by_contra hne
  obtain ⟨a, b, c⟩ := cp_commit t hne
  exact hguard1_0 ((contains_event history (commitEvent t)).2 ⟨ct t, a, by omega, c⟩)

#chain_prove "StartWriteMayBlock/6/guard.2" by
  chain_prepare
  intro h
  exact hguard1_1 (cp_abort t h)

#chain_prove "StartWriteMayBlock/6/guard.3" by
  chain_prepare
  exact hguard2

#chain_prove "StartWriteMayBlock/6/guard.4" by
  chain_prepare
  exact hguard3

#chain_prove "StartWriteMayBlock/6/guard.7" by
  chain_prepare
  have hbtt : bt t ≠ 0 := by
    obtain ⟨i, h1, h2, h3⟩ := (active_or_finalized history t).1 hguard0
    have := cp_pos_began i h1 (by omega)
    rw [h3] at this
    exact this
  have hct : ∀ T, containsEvent history (commitEvent T) = true ↔ ct T ≠ 0 := by
    intro T
    constructor
    · intro h
      obtain ⟨i, h1, h2, h3⟩ := (contains_event history (commitEvent T)).1 h
      have h4 := cp_pos_commit i h1 (by omega) (by rw [h3]; exact (commit_fields T).1)
      rw [h3, (commit_fields T).2] at h4
      omega
    · intro h
      obtain ⟨a, b, c⟩ := cp_commit T h
      exact (contains_event history (commitEvent T)).2 ⟨ct T, a, by omega, c⟩
  have hci : ∀ T, ct T ≠ 0 → chooseIndex history (commitEvent T) = ct T := by
    intro T h
    obtain ⟨a, b, c⟩ := cp_commit T h
    obtain ⟨a2, b2, c2⟩ := choose_index history (commitEvent T) ⟨ct T, a, by omega, c⟩
    have h4 := cp_pos_commit (chooseIndex history (commitEvent T)) a2 (by omega) (by rw [c2]; exact (commit_fields T).1)
    rw [c2, (commit_fields T).2] at h4
    exact h4.symm
  have hbc : containsEvent history (beginEvent t) = true := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    exact (contains_event history (beginEvent t)).2 ⟨bt t, a, by omega, c⟩
  have hbi : chooseIndex history (beginEvent t) = bt t := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    obtain ⟨a2, b2, c2⟩ := choose_index history (beginEvent t) ⟨bt t, a, by omega, c⟩
    have h4 := cp_pos_begin (chooseIndex history (beginEvent t)) a2 (by omega) (by rw [c2]; exact (begin_fields t).1)
    rw [c2, (begin_fields t).2] at h4
    exact h4.symm
  have hconc : ∀ o, (¬containsEvent history (commitEvent o) = true ∨ (if containsEvent history (commitEvent o) = true then chooseIndex history (commitEvent o) else -1) > (if containsEvent history (beginEvent t) = true then chooseIndex history (beginEvent t) else -1)) ↔ (ct o = 0 ∨ bt t < ct o) := by
    intro o
    rw [if_pos hbc, hbi]
    by_cases h : ct o = 0
    · have hn : ¬ containsEvent history (commitEvent o) = true := fun hc => (hct o).1 hc h
      simp [hn, h]
    · have hc := (hct o).2 h
      rw [if_pos hc, hci o h]
      constructor
      · intro hh
        rcases hh with hh | hh
        · exact absurd hc hh
        · right; omega
      · intro hh
        rcases hh with hh | hh
        · exact absurd hh h
        · right; omega
  rw [hguard6]
  exact exists_congr fun o => and_congr_right fun _ => and_congr_right fun _ => hconc o

#chain_prove "StartWriteMayBlock/6/guard.6" by
  chain_prepare
  exact hguard5

#chain_prove "Read/0/guard.5" by
  chain_prepare keep [seq_length_nonneg, subseq_length, subseq_entry_total, history_rank_zero]
  obtain ⟨i0, hi0a, hi0b, hi0c⟩ := (active_or_finalized history t).1 hguard0
  have hbt : bt t ≠ 0 := by
    have := cp_pos_began i0 hi0a (by omega)
    rwa [hi0c] at this
  obtain ⟨hb1, hb2, hb3⟩ := cp_begin t hbt
  obtain ⟨hc1, hc2, hc3⟩ := choose_index history (beginEvent t) ⟨bt t, hb1, by omega, hb3⟩
  have hst : chooseIndex history (beginEvent t) = bt t := by
    have h1 := cp_pos_begin _ hc1 (by omega) (by rw [hc3]; exact (begin_fields t).1)
    rw [hc3, (begin_fields t).2] at h1
    exact h1.symm
  rcases hguard4 with ⟨hl, hx⟩ | ⟨hl, hlen, hx⟩
  · exact Or.inl ⟨hl, hx⟩
  · right
    refine ⟨hl, ?_⟩
    rw [hst] at hlen hx
    obtain ⟨before, hbefore⟩ : ∃ b, b = TLA.TSeq.subSeq history 1 (bt t) := ⟨_, rfl⟩
    rw [← hbefore] at hlen hx
    have hlb : TLA.TSeq.len before = bt t := by
      have := subseq_length history 1 (bt t)
      rw [if_neg (by omega)] at this
      rw [hbefore]; omega
    have hnb : ∀ j, 1 ≤ j → j ≤ bt t → TLA.TSeq.nth before j = TLA.TSeq.nth history j := by
      intro j h1 h2
      rw [hbefore, subseq_entry_total history 1 (bt t) j h1 (by omega)]
      rw [show 1 + j - 1 = j by omega]
    obtain ⟨i, hi1, hi2, hik, hri⟩ := rk_surj (historyRank before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) _ (TLA.TSeq.len before) (seq_length_nonneg before) (history_rank_zero before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (history_rank_keep before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (history_rank_skip before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (TLA.TSeq.len (selectHistory before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k)) hlen (by rw [history_select_length])
    rcases hik with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hkind, hkey, hcont⟩
    · exact absurd h.symm enum_ne_1
    · exact absurd h.symm enum_ne_2
    have he := history_select_entry before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k i hi1 hi2 (Or.inr (Or.inr ⟨rfl, hkind, hkey, hcont⟩))
    have hi2' : i ≤ bt t := by omega
    rw [hri, hnb i hi1 hi2'] at he
    rw [he] at hx
    rw [hnb i hi1 hi2', hx] at hcont
    rw [hnb i hi1 hi2'] at hkind hkey
    obtain ⟨j, hj1, hj2, hj3⟩ := (contains_event before (commitEvent x)).1 hcont
    have hj2' : j ≤ bt t := by omega
    rw [hnb j hj1 hj2'] at hj3
    have hw := cp_pos_write i hi1 (by omega) hkind
    rw [hx, hkey] at hw
    have hc := cp_pos_commit j hj1 (by omega) (by rw [hj3]; exact (commit_fields x).1)
    rw [hj3, (commit_fields x).2] at hc
    have hne : j ≠ bt t := by
      intro h
      rw [h, hb3] at hj3
      have := congrArg eventKind hj3
      rw [(begin_fields t).1, (commit_fields x).1] at this
      exact enum_ne_3 this
    refine ⟨by omega, by omega, by omega⟩

#chain_prove "StartWriteMayBlock/6/guard.5" by
  chain_prepare keep [subseq_length, subseq_entry, subseq_entry_total]
  have hbtt : bt t ≠ 0 := by
    obtain ⟨i, h1, h2, h3⟩ := (active_or_finalized history t).1 hguard0
    have := cp_pos_began i h1 (by omega)
    rw [h3] at this
    exact this
  have hbi : chooseIndex history (beginEvent t) = bt t := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    obtain ⟨a2, b2, c2⟩ := choose_index history (beginEvent t) ⟨bt t, a, by omega, c⟩
    have h4 := cp_pos_begin (chooseIndex history (beginEvent t)) a2 (by omega) (by rw [c2]; exact (begin_fields t).1)
    rw [c2, (begin_fields t).2] at h4
    exact h4.symm
  have hsl : ∀ w, containsEvent (TLA.TSeq.subSeq history (bt t) (TLA.TSeq.len history)) (commitEvent w) = true ↔ (ct w ≠ 0 ∧ bt t < ct w) := by
    intro w
    obtain ⟨ba, bb, bc⟩ := cp_begin t hbtt
    have hlen := subseq_length history (bt t) (TLA.TSeq.len history)
    rw [if_neg (by omega)] at hlen
    constructor
    · intro h
      obtain ⟨j, hj1, hj2, hj3⟩ := (contains_event _ _).1 h
      rw [subseq_entry_total history (bt t) (TLA.TSeq.len history) j hj1 (by omega)] at hj3
      have h4 := cp_pos_commit (bt t + j - 1) (by omega) (by omega) (by rw [hj3]; exact (commit_fields w).1)
      rw [hj3, (commit_fields w).2] at h4
      refine ⟨by omega, ?_⟩
      by_contra hle
      have heq : bt t + j - 1 = bt t := by omega
      rw [heq, bc] at hj3
      have := congrArg eventKind hj3
      rw [(begin_fields t).1, (commit_fields w).1] at this
      exact enum_ne_3 this
    · rintro ⟨h1, h2⟩
      obtain ⟨a, b, c⟩ := cp_commit w h1
      refine (contains_event _ _).2 ⟨ct w - bt t + 1, by omega, by omega, ?_⟩
      rw [subseq_entry_total history (bt t) (TLA.TSeq.len history) _ (by omega) (by omega)]
      have : bt t + (ct w - bt t + 1) - 1 = ct w := by omega
      rw [this]
      exact c
  have hw : ∀ w, containsEvent history (writeEvent w k) = true ↔ wt w k ≠ 0 := by
    intro w
    constructor
    · intro h
      obtain ⟨i, h1, h2, h3⟩ := (contains_event history (writeEvent w k)).1 h
      have h4 := cp_pos_write i h1 (by omega) (by rw [h3]; exact (write_fields w k).1)
      rw [h3, (write_fields w k).2.1, (write_fields w k).2.2] at h4
      omega
    · intro h
      obtain ⟨a, b, c⟩ := cp_write w k h
      exact (contains_event history (writeEvent w k)).2 ⟨wt w k, a, by omega, c⟩
  rw [hguard4, hbi]
  exact exists_congr fun w => by rw [hsl, hw]; tauto

#chain_prove "Read/1/guard.5" by
  chain_prepare keep [seq_length_nonneg, subseq_length, subseq_entry_total, history_rank_zero]
  obtain ⟨i0, hi0a, hi0b, hi0c⟩ := (active_or_finalized history t).1 hguard0
  have hbt : bt t ≠ 0 := by
    have := cp_pos_began i0 hi0a (by omega)
    rwa [hi0c] at this
  obtain ⟨hb1, hb2, hb3⟩ := cp_begin t hbt
  obtain ⟨hc1, hc2, hc3⟩ := choose_index history (beginEvent t) ⟨bt t, hb1, by omega, hb3⟩
  have hst : chooseIndex history (beginEvent t) = bt t := by
    have h1 := cp_pos_begin _ hc1 (by omega) (by rw [hc3]; exact (begin_fields t).1)
    rw [hc3, (begin_fields t).2] at h1
    exact h1.symm
  rcases hguard4 with ⟨hl, hx⟩ | ⟨hl, hlen, hx⟩
  · exact Or.inl ⟨hl, hx⟩
  · right
    refine ⟨hl, ?_⟩
    rw [hst] at hlen hx
    obtain ⟨before, hbefore⟩ : ∃ b, b = TLA.TSeq.subSeq history 1 (bt t) := ⟨_, rfl⟩
    rw [← hbefore] at hlen hx
    have hlb : TLA.TSeq.len before = bt t := by
      have := subseq_length history 1 (bt t)
      rw [if_neg (by omega)] at this
      rw [hbefore]; omega
    have hnb : ∀ j, 1 ≤ j → j ≤ bt t → TLA.TSeq.nth before j = TLA.TSeq.nth history j := by
      intro j h1 h2
      rw [hbefore, subseq_entry_total history 1 (bt t) j h1 (by omega)]
      rw [show 1 + j - 1 = j by omega]
    obtain ⟨i, hi1, hi2, hik, hri⟩ := rk_surj (historyRank before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) _ (TLA.TSeq.len before) (seq_length_nonneg before) (history_rank_zero before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (history_rank_keep before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (history_rank_skip before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (TLA.TSeq.len (selectHistory before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k)) hlen (by rw [history_select_length])
    rcases hik with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hkind, hkey, hcont⟩
    · exact absurd h.symm enum_ne_1
    · exact absurd h.symm enum_ne_2
    have he := history_select_entry before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k i hi1 hi2 (Or.inr (Or.inr ⟨rfl, hkind, hkey, hcont⟩))
    have hi2' : i ≤ bt t := by omega
    rw [hri, hnb i hi1 hi2'] at he
    rw [he] at hx
    rw [hnb i hi1 hi2', hx] at hcont
    rw [hnb i hi1 hi2'] at hkind hkey
    obtain ⟨j, hj1, hj2, hj3⟩ := (contains_event before (commitEvent x)).1 hcont
    have hj2' : j ≤ bt t := by omega
    rw [hnb j hj1 hj2'] at hj3
    have hw := cp_pos_write i hi1 (by omega) hkind
    rw [hx, hkey] at hw
    have hc := cp_pos_commit j hj1 (by omega) (by rw [hj3]; exact (commit_fields x).1)
    rw [hj3, (commit_fields x).2] at hc
    have hne : j ≠ bt t := by
      intro h
      rw [h, hb3] at hj3
      have := congrArg eventKind hj3
      rw [(begin_fields t).1, (commit_fields x).1] at this
      exact enum_ne_3 this
    refine ⟨by omega, by omega, by omega⟩

#chain_prove "Read/2/guard.5" by
  chain_prepare keep [seq_length_nonneg, subseq_length, subseq_entry_total, history_rank_zero]
  obtain ⟨i0, hi0a, hi0b, hi0c⟩ := (active_or_finalized history t).1 hguard0
  have hbt : bt t ≠ 0 := by
    have := cp_pos_began i0 hi0a (by omega)
    rwa [hi0c] at this
  obtain ⟨hb1, hb2, hb3⟩ := cp_begin t hbt
  obtain ⟨hc1, hc2, hc3⟩ := choose_index history (beginEvent t) ⟨bt t, hb1, by omega, hb3⟩
  have hst : chooseIndex history (beginEvent t) = bt t := by
    have h1 := cp_pos_begin _ hc1 (by omega) (by rw [hc3]; exact (begin_fields t).1)
    rw [hc3, (begin_fields t).2] at h1
    exact h1.symm
  rcases hguard4 with ⟨hl, hx⟩ | ⟨hl, hlen, hx⟩
  · exact Or.inl ⟨hl, hx⟩
  · right
    refine ⟨hl, ?_⟩
    rw [hst] at hlen hx
    obtain ⟨before, hbefore⟩ : ∃ b, b = TLA.TSeq.subSeq history 1 (bt t) := ⟨_, rfl⟩
    rw [← hbefore] at hlen hx
    have hlb : TLA.TSeq.len before = bt t := by
      have := subseq_length history 1 (bt t)
      rw [if_neg (by omega)] at this
      rw [hbefore]; omega
    have hnb : ∀ j, 1 ≤ j → j ≤ bt t → TLA.TSeq.nth before j = TLA.TSeq.nth history j := by
      intro j h1 h2
      rw [hbefore, subseq_entry_total history 1 (bt t) j h1 (by omega)]
      rw [show 1 + j - 1 = j by omega]
    obtain ⟨i, hi1, hi2, hik, hri⟩ := rk_surj (historyRank before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) _ (TLA.TSeq.len before) (seq_length_nonneg before) (history_rank_zero before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (history_rank_keep before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (history_rank_skip before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (TLA.TSeq.len (selectHistory before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k)) hlen (by rw [history_select_length])
    rcases hik with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hkind, hkey, hcont⟩
    · exact absurd h.symm enum_ne_1
    · exact absurd h.symm enum_ne_2
    have he := history_select_entry before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k i hi1 hi2 (Or.inr (Or.inr ⟨rfl, hkind, hkey, hcont⟩))
    have hi2' : i ≤ bt t := by omega
    rw [hri, hnb i hi1 hi2'] at he
    rw [he] at hx
    rw [hnb i hi1 hi2', hx] at hcont
    rw [hnb i hi1 hi2'] at hkind hkey
    obtain ⟨j, hj1, hj2, hj3⟩ := (contains_event before (commitEvent x)).1 hcont
    have hj2' : j ≤ bt t := by omega
    rw [hnb j hj1 hj2'] at hj3
    have hw := cp_pos_write i hi1 (by omega) hkind
    rw [hx, hkey] at hw
    have hc := cp_pos_commit j hj1 (by omega) (by rw [hj3]; exact (commit_fields x).1)
    rw [hj3, (commit_fields x).2] at hc
    have hne : j ≠ bt t := by
      intro h
      rw [h, hb3] at hj3
      have := congrArg eventKind hj3
      rw [(begin_fields t).1, (commit_fields x).1] at this
      exact enum_ne_3 this
    refine ⟨by omega, by omega, by omega⟩

#chain_prove "property/CahillSerializable" by
  chain_prepare keep [history_rank_zero, seq_length_nonneg]
  have rk : ∀ (R : ℤ → ℤ) (keep : ℤ → Prop) (n : ℤ), 0 ≤ n → R 0 = 0 →
      (∀ i, 1 ≤ i → i ≤ n → keep i → R i = R (i - 1) + 1) →
      (∀ i, 1 ≤ i → i ≤ n → ¬ keep i → R i = R (i - 1)) →
      (∀ i j, 0 ≤ i → i ≤ j → j ≤ n → R i ≤ R j) ∧
      (∀ i j, 0 ≤ i → i < j → j ≤ n → keep j → R i < R j) ∧
      (∀ m, 1 ≤ m → m ≤ R n → ∃ i, 1 ≤ i ∧ i ≤ n ∧ keep i ∧ R i = m) := by
    intro R keep n hn0 hR0 hk hs
    have hkey : ∀ m, 1 ≤ m → m ≤ n → R (m - 1) ≤ R m ∧ (keep m → R (m - 1) < R m) := by
      intro m m1 m2
      by_cases hkm : keep m
      · have := hk m m1 m2 hkm
        exact ⟨by omega, fun _ => by omega⟩
      · have := hs m m1 m2 hkm
        exact ⟨by omega, fun h => absurd h hkm⟩
    have mono : ∀ (d : ℕ) (i : ℤ), 0 ≤ i → i + (d : ℤ) ≤ n → R i ≤ R (i + (d : ℤ)) := by
      intro d
      induction d with
      | zero => intro i _ _; simp
      | succ d ih =>
        intro i i0 hn
        have h1 := ih i i0 (by omega)
        have h2 := (hkey (i + ((d + 1 : ℕ) : ℤ)) (by omega) hn).1
        have e : i + ((d + 1 : ℕ) : ℤ) - 1 = i + (d : ℤ) := by omega
        rw [e] at h2
        omega
    have hmono : ∀ i j, 0 ≤ i → i ≤ j → j ≤ n → R i ≤ R j := by
      intro i j i0 ij jn
      have := mono (j - i).toNat i i0 (by rw [Int.toNat_of_nonneg (by omega)]; omega)
      rw [Int.toNat_of_nonneg (by omega)] at this
      have e : i + (j - i) = j := by omega
      rw [e] at this
      exact this
    refine ⟨hmono, ?_, ?_⟩
    · intro i j i0 ij jn kj
      have h1 := hmono i (j - 1) i0 (by omega) (by omega)
      have h2 := (hkey j (by omega) jn).2 kj
      omega
    · have surj : ∀ (d : ℕ), (d : ℤ) ≤ n → ∀ m, 1 ≤ m → m ≤ R d → ∃ i, 1 ≤ i ∧ i ≤ (d : ℤ) ∧ keep i ∧ R i = m := by
        intro d
        induction d with
        | zero => intro _ m m1 m2; simp only [Nat.cast_zero, hR0] at m2; omega
        | succ d ih =>
          intro hd m m1 m2
          have e : ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) := by omega
          by_cases hkd : keep ((d + 1 : ℕ) : ℤ)
          · have := hk _ (by omega) hd hkd
            rw [e] at this
            by_cases hm : m = R ((d + 1 : ℕ) : ℤ)
            · exact ⟨_, by omega, le_refl _, hkd, hm.symm⟩
            · obtain ⟨i, i1, i2, i3, i4⟩ := ih (by omega) m m1 (by omega)
              exact ⟨i, i1, by omega, i3, i4⟩
          · have := hs _ (by omega) hd hkd
            rw [e] at this
            obtain ⟨i, i1, i2, i3, i4⟩ := ih (by omega) m m1 (by omega)
            exact ⟨i, i1, by omega, i3, i4⟩
      intro m m1 m2
      have := surj n.toNat (le_of_eq (Int.toNat_of_nonneg hn0)) m m1 (by rw [Int.toNat_of_nonneg hn0]; exact m2)
      rw [Int.toNat_of_nonneg hn0] at this
      exact this
  subst left_1
  intro t hr
  rw [serialization_graph_reachability] at hr
  obtain ⟨p, hp2, hp1, hpn, hpe⟩ := hr
  apply left t
  refine ⟨p, hp2, hp1, hpn, fun i hi1 hi2 => ?_⟩
  rw [lam0_pt]
  have he := hpe i hi1 hi2
  clear hpe
  generalize TLA.TSeq.nth p i = t1 at he ⊢
  generalize TLA.TSeq.nth p (i + 1) = t2 at he ⊢
  obtain ⟨idx, hidx⟩ : ∃ idx : historySeq → event → ℤ, ∀ s e, idx s e = if containsEvent s e = true then chooseIndex s e else -1 := ⟨_, fun _ _ => rfl⟩
  simp only [← hidx] at he
  obtain ⟨hc1, hc2, hne, x, hx⟩ := he
  have hlenh := seq_length_nonneg history
  have hlen := history_select_length history CahillSSI_v3.HistoryFilter_EnumClass.byCommit x
  have hR0 := history_rank_zero history CahillSSI_v3.HistoryFilter_EnumClass.byCommit x
  have hentry : ∀ i, 1 ≤ i → i ≤ TLA.TSeq.len history → containsEvent history (commitEvent (eventTxn (TLA.TSeq.nth history i))) = true → TLA.TSeq.nth (selectHistory history CahillSSI_v3.HistoryFilter_EnumClass.byCommit x) (historyRank history CahillSSI_v3.HistoryFilter_EnumClass.byCommit x i) = TLA.TSeq.nth history i :=
    fun i i1 i2 ik => history_select_entry _ _ _ i i1 i2 (Or.inl ⟨rfl, ik⟩)
  obtain ⟨hmono, hstrict, hsurj⟩ := rk (historyRank history CahillSSI_v3.HistoryFilter_EnumClass.byCommit x)
    (fun i => containsEvent history (commitEvent (eventTxn (TLA.TSeq.nth history i))) = true) (TLA.TSeq.len history) hlenh
    (history_rank_zero _ _ _)
    (fun i i1 i2 ik => history_rank_keep _ _ _ i i1 i2 (Or.inl ⟨rfl, ik⟩))
    (fun i i1 i2 ik => history_rank_skip _ _ _ i i1 i2 (by
      rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      exacts [ik h, enum_ne_0 h, enum_ne_1 h]))
  generalize historyRank history CahillSSI_v3.HistoryFilter_EnumClass.byCommit x = R at hlen hentry hmono hstrict hsurj hR0
  generalize selectHistory history CahillSSI_v3.HistoryFilter_EnumClass.byCommit x = ch at hlen hentry hx
  have hct : ∀ t, containsEvent history (commitEvent t) = true → 1 ≤ ct t ∧ ct t ≤ TLA.TSeq.len history := by
    intro t ht
    obtain ⟨i, i1, i2, i3⟩ := (contains_event history _).1 ht
    have := left_8 i i1 i2 (by rw [i3]; exact (commit_fields t).1)
    rw [i3, (commit_fields t).2] at this
    exact ⟨by omega, by omega⟩
  have hidxE : ∀ e, containsEvent ch e = true → ∃ j, 1 ≤ j ∧ j ≤ TLA.TSeq.len history ∧ TLA.TSeq.nth history j = e ∧ idx ch e = R j := by
    intro e hc
    obtain ⟨c1, c2, c3⟩ := choose_index ch e ((contains_event ch e).1 hc)
    obtain ⟨j, j1, j2, jk, jR⟩ := hsurj (chooseIndex ch e) c1 (by rw [← hlen]; exact c2)
    refine ⟨j, j1, j2, ?_, ?_⟩
    · rw [← hentry j j1 j2 jk, jR, c3]
    · rw [hidx, if_pos hc, jR]
  have hIn : ∀ i, 1 ≤ i → i ≤ TLA.TSeq.len history → containsEvent history (commitEvent (eventTxn (TLA.TSeq.nth history i))) = true → containsEvent ch (TLA.TSeq.nth history i) = true := by
    intro i i1 i2 ik
    rw [contains_event]
    refine ⟨R i, ?_, ?_, hentry i i1 i2 ik⟩
    · have := hstrict 0 i (le_refl 0) (by omega) i2 ik
      omega
    · rw [hlen]; exact hmono i _ (by omega) i2 (le_refl _)
  have hcom : ∀ t, containsEvent history (commitEvent t) = true → idx ch (commitEvent t) = R (ct t) := by
    intro t ht
    obtain ⟨c1, c2⟩ := hct t ht
    have hn := (left_3 t (by omega)).2.2
    have hin := hIn (ct t) c1 c2 (by rw [hn, (commit_fields t).2]; exact ht)
    rw [hn] at hin
    obtain ⟨j, j1, j2, j3, j4⟩ := hidxE _ hin
    have := left_8 j j1 j2 (by rw [j3]; exact (commit_fields t).1)
    rw [j3, (commit_fields t).2] at this
    rw [j4, this]
  have hbt : ∀ t, containsEvent history (commitEvent t) = true → 1 ≤ bt t ∧ bt t ≤ TLA.TSeq.len history := by
    intro t ht
    obtain ⟨c1, c2⟩ := hct t ht
    have hn := (left_3 t (by omega)).2.2
    have h11 := left_11 (ct t) c1 c2
    rw [hn, (commit_fields t).2] at h11
    have := left_2 t h11
    exact ⟨this.1, this.2.1⟩
  have hbeg : ∀ t, containsEvent history (commitEvent t) = true → idx ch (beginEvent t) = R (bt t) := by
    intro t ht
    obtain ⟨c1, c2⟩ := hbt t ht
    have hn := (left_2 t (by omega)).2.2
    have hin := hIn (bt t) c1 c2 (by rw [hn, (begin_fields t).2]; exact ht)
    rw [hn] at hin
    obtain ⟨j, j1, j2, j3, j4⟩ := hidxE _ hin
    have := left_7 j j1 j2 (by rw [j3]; exact (begin_fields t).1)
    rw [j3, (begin_fields t).2] at this
    rw [j4, this]
  have hwr : ∀ t, idx ch (writeEvent t x) ≠ -1 → idx ch (writeEvent t x) = R (wt t x) ∧ 1 ≤ wt t x ∧ wt t x ≤ TLA.TSeq.len history := by
    intro t ht
    have hce : containsEvent ch (writeEvent t x) = true := by
      by_contra hn
      rw [hidx, if_neg hn] at ht
      exact ht rfl
    obtain ⟨j, j1, j2, j4, j5⟩ := hidxE _ hce
    have := left_9 j j1 j2 (by rw [j4]; exact (write_fields t x).1)
    rw [j4, (write_fields t x).2.1, (write_fields t x).2.2] at this
    rw [j5, this]
    exact ⟨rfl, j1, j2⟩
  have hlt : ∀ a b, 0 ≤ a → a ≤ TLA.TSeq.len history → 0 ≤ b → b ≤ TLA.TSeq.len history → R a < R b → a < b := by
    intro a b a0 a1 b0 b1 hab
    by_contra hn
    have := hmono b a b0 (by omega) a1
    omega
  have hrdH : ∀ t, readKeys history t x = true → rd t x = true := by
    intro t hh
    obtain ⟨i, i1, i2, i3, i4, i5⟩ := (read_keys history t x).1 hh
    have := left_10 i i1 i2 i3
    rw [i4, i5] at this
    exact this
  have hrdC : ∀ t, readKeys ch t x = true → readKeys history t x = true := by
    intro t hr
    obtain ⟨j, j1, j2, j3, j4, j5⟩ := (read_keys ch t x).1 hr
    obtain ⟨i, i1, i2, ik, iR⟩ := hsurj j j1 (by rw [← hlen]; exact j2)
    have he := hentry i i1 i2 ik
    rw [iR] at he
    rw [he] at j3 j4 j5
    exact (read_keys history t x).2 ⟨i, i1, i2, j3, j4, j5⟩
  have hct1 := hct t1 hc1
  have hct2 := hct t2 hc2
  refine ⟨by omega, by omega, hne, x, ?_⟩
  rcases hx with ⟨w1, w2, w3⟩ | ⟨w1, r2, w3⟩ | ⟨r1, w2, w3⟩
  · obtain ⟨e1, a1, a2⟩ := hwr t1 w1
    obtain ⟨e2, b1, b2⟩ := hwr t2 w2
    rw [e1, e2] at w3
    exact Or.inl ⟨by omega, by omega, hlt _ _ (by omega) a2 (by omega) b2 w3⟩
  · obtain ⟨e1, a1, a2⟩ := hwr t1 w1
    have hb2 := hbt t2 hc2
    rw [hcom t1 hc1, hbeg t2 hc2] at w3
    exact Or.inr (Or.inl ⟨by omega, hrdH t2 (hrdC t2 r2), hlt _ _ (by omega) hct1.2 (by omega) hb2.2 w3⟩)
  · obtain ⟨e2, b1, b2⟩ := hwr t2 w2
    have hb1 := hbt t1 hc1
    rw [hbeg t1 hc1, hcom t2 hc2] at w3
    exact Or.inr (Or.inr ⟨hrdH t1 r1, by omega, hlt _ _ (by omega) hb1.2 (by omega) hct2.2 w3⟩)

#chain_prove "StartWriteMayBlock/5/guard.5" by
  chain_prepare keep [subseq_length, subseq_entry, subseq_entry_total]
  have hbtt : bt t ≠ 0 := by
    obtain ⟨i, h1, h2, h3⟩ := (active_or_finalized history t).1 hguard0
    have := cp_pos_began i h1 (by omega)
    rw [h3] at this
    exact this
  have hbi : chooseIndex history (beginEvent t) = bt t := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    obtain ⟨a2, b2, c2⟩ := choose_index history (beginEvent t) ⟨bt t, a, by omega, c⟩
    have h4 := cp_pos_begin (chooseIndex history (beginEvent t)) a2 (by omega) (by rw [c2]; exact (begin_fields t).1)
    rw [c2, (begin_fields t).2] at h4
    exact h4.symm
  have hsl : ∀ w, containsEvent (TLA.TSeq.subSeq history (bt t) (TLA.TSeq.len history)) (commitEvent w) = true ↔ (ct w ≠ 0 ∧ bt t < ct w) := by
    intro w
    obtain ⟨ba, bb, bc⟩ := cp_begin t hbtt
    have hlen := subseq_length history (bt t) (TLA.TSeq.len history)
    rw [if_neg (by omega)] at hlen
    constructor
    · intro h
      obtain ⟨j, hj1, hj2, hj3⟩ := (contains_event _ _).1 h
      rw [subseq_entry_total history (bt t) (TLA.TSeq.len history) j hj1 (by omega)] at hj3
      have h4 := cp_pos_commit (bt t + j - 1) (by omega) (by omega) (by rw [hj3]; exact (commit_fields w).1)
      rw [hj3, (commit_fields w).2] at h4
      refine ⟨by omega, ?_⟩
      by_contra hle
      have heq : bt t + j - 1 = bt t := by omega
      rw [heq, bc] at hj3
      have := congrArg eventKind hj3
      rw [(begin_fields t).1, (commit_fields w).1] at this
      exact enum_ne_3 this
    · rintro ⟨h1, h2⟩
      obtain ⟨a, b, c⟩ := cp_commit w h1
      refine (contains_event _ _).2 ⟨ct w - bt t + 1, by omega, by omega, ?_⟩
      rw [subseq_entry_total history (bt t) (TLA.TSeq.len history) _ (by omega) (by omega)]
      have : bt t + (ct w - bt t + 1) - 1 = ct w := by omega
      rw [this]
      exact c
  have hw : ∀ w, containsEvent history (writeEvent w k) = true ↔ wt w k ≠ 0 := by
    intro w
    constructor
    · intro h
      obtain ⟨i, h1, h2, h3⟩ := (contains_event history (writeEvent w k)).1 h
      have h4 := cp_pos_write i h1 (by omega) (by rw [h3]; exact (write_fields w k).1)
      rw [h3, (write_fields w k).2.1, (write_fields w k).2.2] at h4
      omega
    · intro h
      obtain ⟨a, b, c⟩ := cp_write w k h
      exact (contains_event history (writeEvent w k)).2 ⟨wt w k, a, by omega, c⟩
  rw [hguard4, hbi]
  exact exists_congr fun w => by rw [hsl, hw]; tauto

#chain_prove "StartWriteMayBlock/4/guard.5" by
  chain_prepare keep [subseq_length, subseq_entry, subseq_entry_total]
  have hbtt : bt t ≠ 0 := by
    obtain ⟨i, h1, h2, h3⟩ := (active_or_finalized history t).1 hguard0
    have := cp_pos_began i h1 (by omega)
    rw [h3] at this
    exact this
  have hbi : chooseIndex history (beginEvent t) = bt t := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    obtain ⟨a2, b2, c2⟩ := choose_index history (beginEvent t) ⟨bt t, a, by omega, c⟩
    have h4 := cp_pos_begin (chooseIndex history (beginEvent t)) a2 (by omega) (by rw [c2]; exact (begin_fields t).1)
    rw [c2, (begin_fields t).2] at h4
    exact h4.symm
  have hsl : ∀ w, containsEvent (TLA.TSeq.subSeq history (bt t) (TLA.TSeq.len history)) (commitEvent w) = true ↔ (ct w ≠ 0 ∧ bt t < ct w) := by
    intro w
    obtain ⟨ba, bb, bc⟩ := cp_begin t hbtt
    have hlen := subseq_length history (bt t) (TLA.TSeq.len history)
    rw [if_neg (by omega)] at hlen
    constructor
    · intro h
      obtain ⟨j, hj1, hj2, hj3⟩ := (contains_event _ _).1 h
      rw [subseq_entry_total history (bt t) (TLA.TSeq.len history) j hj1 (by omega)] at hj3
      have h4 := cp_pos_commit (bt t + j - 1) (by omega) (by omega) (by rw [hj3]; exact (commit_fields w).1)
      rw [hj3, (commit_fields w).2] at h4
      refine ⟨by omega, ?_⟩
      by_contra hle
      have heq : bt t + j - 1 = bt t := by omega
      rw [heq, bc] at hj3
      have := congrArg eventKind hj3
      rw [(begin_fields t).1, (commit_fields w).1] at this
      exact enum_ne_3 this
    · rintro ⟨h1, h2⟩
      obtain ⟨a, b, c⟩ := cp_commit w h1
      refine (contains_event _ _).2 ⟨ct w - bt t + 1, by omega, by omega, ?_⟩
      rw [subseq_entry_total history (bt t) (TLA.TSeq.len history) _ (by omega) (by omega)]
      have : bt t + (ct w - bt t + 1) - 1 = ct w := by omega
      rw [this]
      exact c
  have hw : ∀ w, containsEvent history (writeEvent w k) = true ↔ wt w k ≠ 0 := by
    intro w
    constructor
    · intro h
      obtain ⟨i, h1, h2, h3⟩ := (contains_event history (writeEvent w k)).1 h
      have h4 := cp_pos_write i h1 (by omega) (by rw [h3]; exact (write_fields w k).1)
      rw [h3, (write_fields w k).2.1, (write_fields w k).2.2] at h4
      omega
    · intro h
      obtain ⟨a, b, c⟩ := cp_write w k h
      exact (contains_event history (writeEvent w k)).2 ⟨wt w k, a, by omega, c⟩
  rw [hguard4, hbi]
  exact exists_congr fun w => by rw [hsl, hw]; tauto

#chain_prove "StartWriteMayBlock/3/guard.5" by
  chain_prepare keep [subseq_length, subseq_entry, subseq_entry_total]
  have hbtt : bt t ≠ 0 := by
    obtain ⟨i, h1, h2, h3⟩ := (active_or_finalized history t).1 hguard0
    have := cp_pos_began i h1 (by omega)
    rw [h3] at this
    exact this
  have hbi : chooseIndex history (beginEvent t) = bt t := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    obtain ⟨a2, b2, c2⟩ := choose_index history (beginEvent t) ⟨bt t, a, by omega, c⟩
    have h4 := cp_pos_begin (chooseIndex history (beginEvent t)) a2 (by omega) (by rw [c2]; exact (begin_fields t).1)
    rw [c2, (begin_fields t).2] at h4
    exact h4.symm
  have hsl : ∀ w, containsEvent (TLA.TSeq.subSeq history (bt t) (TLA.TSeq.len history)) (commitEvent w) = true ↔ (ct w ≠ 0 ∧ bt t < ct w) := by
    intro w
    obtain ⟨ba, bb, bc⟩ := cp_begin t hbtt
    have hlen := subseq_length history (bt t) (TLA.TSeq.len history)
    rw [if_neg (by omega)] at hlen
    constructor
    · intro h
      obtain ⟨j, hj1, hj2, hj3⟩ := (contains_event _ _).1 h
      rw [subseq_entry_total history (bt t) (TLA.TSeq.len history) j hj1 (by omega)] at hj3
      have h4 := cp_pos_commit (bt t + j - 1) (by omega) (by omega) (by rw [hj3]; exact (commit_fields w).1)
      rw [hj3, (commit_fields w).2] at h4
      refine ⟨by omega, ?_⟩
      by_contra hle
      have heq : bt t + j - 1 = bt t := by omega
      rw [heq, bc] at hj3
      have := congrArg eventKind hj3
      rw [(begin_fields t).1, (commit_fields w).1] at this
      exact enum_ne_3 this
    · rintro ⟨h1, h2⟩
      obtain ⟨a, b, c⟩ := cp_commit w h1
      refine (contains_event _ _).2 ⟨ct w - bt t + 1, by omega, by omega, ?_⟩
      rw [subseq_entry_total history (bt t) (TLA.TSeq.len history) _ (by omega) (by omega)]
      have : bt t + (ct w - bt t + 1) - 1 = ct w := by omega
      rw [this]
      exact c
  have hw : ∀ w, containsEvent history (writeEvent w k) = true ↔ wt w k ≠ 0 := by
    intro w
    constructor
    · intro h
      obtain ⟨i, h1, h2, h3⟩ := (contains_event history (writeEvent w k)).1 h
      have h4 := cp_pos_write i h1 (by omega) (by rw [h3]; exact (write_fields w k).1)
      rw [h3, (write_fields w k).2.1, (write_fields w k).2.2] at h4
      omega
    · intro h
      obtain ⟨a, b, c⟩ := cp_write w k h
      exact (contains_event history (writeEvent w k)).2 ⟨wt w k, a, by omega, c⟩
  rw [hguard4, hbi]
  exact exists_congr fun w => by rw [hsl, hw]; tauto

#chain_prove "StartWriteMayBlock/2/guard.5" by
  chain_prepare keep [subseq_length, subseq_entry, subseq_entry_total]
  have hbtt : bt t ≠ 0 := by
    obtain ⟨i, h1, h2, h3⟩ := (active_or_finalized history t).1 hguard0
    have := cp_pos_began i h1 (by omega)
    rw [h3] at this
    exact this
  have hbi : chooseIndex history (beginEvent t) = bt t := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    obtain ⟨a2, b2, c2⟩ := choose_index history (beginEvent t) ⟨bt t, a, by omega, c⟩
    have h4 := cp_pos_begin (chooseIndex history (beginEvent t)) a2 (by omega) (by rw [c2]; exact (begin_fields t).1)
    rw [c2, (begin_fields t).2] at h4
    exact h4.symm
  have hsl : ∀ w, containsEvent (TLA.TSeq.subSeq history (bt t) (TLA.TSeq.len history)) (commitEvent w) = true ↔ (ct w ≠ 0 ∧ bt t < ct w) := by
    intro w
    obtain ⟨ba, bb, bc⟩ := cp_begin t hbtt
    have hlen := subseq_length history (bt t) (TLA.TSeq.len history)
    rw [if_neg (by omega)] at hlen
    constructor
    · intro h
      obtain ⟨j, hj1, hj2, hj3⟩ := (contains_event _ _).1 h
      rw [subseq_entry_total history (bt t) (TLA.TSeq.len history) j hj1 (by omega)] at hj3
      have h4 := cp_pos_commit (bt t + j - 1) (by omega) (by omega) (by rw [hj3]; exact (commit_fields w).1)
      rw [hj3, (commit_fields w).2] at h4
      refine ⟨by omega, ?_⟩
      by_contra hle
      have heq : bt t + j - 1 = bt t := by omega
      rw [heq, bc] at hj3
      have := congrArg eventKind hj3
      rw [(begin_fields t).1, (commit_fields w).1] at this
      exact enum_ne_3 this
    · rintro ⟨h1, h2⟩
      obtain ⟨a, b, c⟩ := cp_commit w h1
      refine (contains_event _ _).2 ⟨ct w - bt t + 1, by omega, by omega, ?_⟩
      rw [subseq_entry_total history (bt t) (TLA.TSeq.len history) _ (by omega) (by omega)]
      have : bt t + (ct w - bt t + 1) - 1 = ct w := by omega
      rw [this]
      exact c
  have hw : ∀ w, containsEvent history (writeEvent w k) = true ↔ wt w k ≠ 0 := by
    intro w
    constructor
    · intro h
      obtain ⟨i, h1, h2, h3⟩ := (contains_event history (writeEvent w k)).1 h
      have h4 := cp_pos_write i h1 (by omega) (by rw [h3]; exact (write_fields w k).1)
      rw [h3, (write_fields w k).2.1, (write_fields w k).2.2] at h4
      omega
    · intro h
      obtain ⟨a, b, c⟩ := cp_write w k h
      exact (contains_event history (writeEvent w k)).2 ⟨wt w k, a, by omega, c⟩
  rw [hguard4, hbi]
  exact exists_congr fun w => by rw [hsl, hw]; tauto

#chain_prove "StartWriteMayBlock/1/guard.5" by
  chain_prepare keep [subseq_length, subseq_entry, subseq_entry_total]
  have hbtt : bt t ≠ 0 := by
    obtain ⟨i, h1, h2, h3⟩ := (active_or_finalized history t).1 hguard0
    have := cp_pos_began i h1 (by omega)
    rw [h3] at this
    exact this
  have hbi : chooseIndex history (beginEvent t) = bt t := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    obtain ⟨a2, b2, c2⟩ := choose_index history (beginEvent t) ⟨bt t, a, by omega, c⟩
    have h4 := cp_pos_begin (chooseIndex history (beginEvent t)) a2 (by omega) (by rw [c2]; exact (begin_fields t).1)
    rw [c2, (begin_fields t).2] at h4
    exact h4.symm
  have hsl : ∀ w, containsEvent (TLA.TSeq.subSeq history (bt t) (TLA.TSeq.len history)) (commitEvent w) = true ↔ (ct w ≠ 0 ∧ bt t < ct w) := by
    intro w
    obtain ⟨ba, bb, bc⟩ := cp_begin t hbtt
    have hlen := subseq_length history (bt t) (TLA.TSeq.len history)
    rw [if_neg (by omega)] at hlen
    constructor
    · intro h
      obtain ⟨j, hj1, hj2, hj3⟩ := (contains_event _ _).1 h
      rw [subseq_entry_total history (bt t) (TLA.TSeq.len history) j hj1 (by omega)] at hj3
      have h4 := cp_pos_commit (bt t + j - 1) (by omega) (by omega) (by rw [hj3]; exact (commit_fields w).1)
      rw [hj3, (commit_fields w).2] at h4
      refine ⟨by omega, ?_⟩
      by_contra hle
      have heq : bt t + j - 1 = bt t := by omega
      rw [heq, bc] at hj3
      have := congrArg eventKind hj3
      rw [(begin_fields t).1, (commit_fields w).1] at this
      exact enum_ne_3 this
    · rintro ⟨h1, h2⟩
      obtain ⟨a, b, c⟩ := cp_commit w h1
      refine (contains_event _ _).2 ⟨ct w - bt t + 1, by omega, by omega, ?_⟩
      rw [subseq_entry_total history (bt t) (TLA.TSeq.len history) _ (by omega) (by omega)]
      have : bt t + (ct w - bt t + 1) - 1 = ct w := by omega
      rw [this]
      exact c
  have hw : ∀ w, containsEvent history (writeEvent w k) = true ↔ wt w k ≠ 0 := by
    intro w
    constructor
    · intro h
      obtain ⟨i, h1, h2, h3⟩ := (contains_event history (writeEvent w k)).1 h
      have h4 := cp_pos_write i h1 (by omega) (by rw [h3]; exact (write_fields w k).1)
      rw [h3, (write_fields w k).2.1, (write_fields w k).2.2] at h4
      omega
    · intro h
      obtain ⟨a, b, c⟩ := cp_write w k h
      exact (contains_event history (writeEvent w k)).2 ⟨wt w k, a, by omega, c⟩
  rw [hguard4, hbi]
  exact exists_congr fun w => by rw [hsl, hw]; tauto

#chain_prove "StartWriteMayBlock/0/guard.5" by
  chain_prepare keep [subseq_length, subseq_entry, subseq_entry_total]
  have hbtt : bt t ≠ 0 := by
    obtain ⟨i, h1, h2, h3⟩ := (active_or_finalized history t).1 hguard0
    have := cp_pos_began i h1 (by omega)
    rw [h3] at this
    exact this
  have hbi : chooseIndex history (beginEvent t) = bt t := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    obtain ⟨a2, b2, c2⟩ := choose_index history (beginEvent t) ⟨bt t, a, by omega, c⟩
    have h4 := cp_pos_begin (chooseIndex history (beginEvent t)) a2 (by omega) (by rw [c2]; exact (begin_fields t).1)
    rw [c2, (begin_fields t).2] at h4
    exact h4.symm
  have hsl : ∀ w, containsEvent (TLA.TSeq.subSeq history (bt t) (TLA.TSeq.len history)) (commitEvent w) = true ↔ (ct w ≠ 0 ∧ bt t < ct w) := by
    intro w
    obtain ⟨ba, bb, bc⟩ := cp_begin t hbtt
    have hlen := subseq_length history (bt t) (TLA.TSeq.len history)
    rw [if_neg (by omega)] at hlen
    constructor
    · intro h
      obtain ⟨j, hj1, hj2, hj3⟩ := (contains_event _ _).1 h
      rw [subseq_entry_total history (bt t) (TLA.TSeq.len history) j hj1 (by omega)] at hj3
      have h4 := cp_pos_commit (bt t + j - 1) (by omega) (by omega) (by rw [hj3]; exact (commit_fields w).1)
      rw [hj3, (commit_fields w).2] at h4
      refine ⟨by omega, ?_⟩
      by_contra hle
      have heq : bt t + j - 1 = bt t := by omega
      rw [heq, bc] at hj3
      have := congrArg eventKind hj3
      rw [(begin_fields t).1, (commit_fields w).1] at this
      exact enum_ne_3 this
    · rintro ⟨h1, h2⟩
      obtain ⟨a, b, c⟩ := cp_commit w h1
      refine (contains_event _ _).2 ⟨ct w - bt t + 1, by omega, by omega, ?_⟩
      rw [subseq_entry_total history (bt t) (TLA.TSeq.len history) _ (by omega) (by omega)]
      have : bt t + (ct w - bt t + 1) - 1 = ct w := by omega
      rw [this]
      exact c
  have hw : ∀ w, containsEvent history (writeEvent w k) = true ↔ wt w k ≠ 0 := by
    intro w
    constructor
    · intro h
      obtain ⟨i, h1, h2, h3⟩ := (contains_event history (writeEvent w k)).1 h
      have h4 := cp_pos_write i h1 (by omega) (by rw [h3]; exact (write_fields w k).1)
      rw [h3, (write_fields w k).2.1, (write_fields w k).2.2] at h4
      omega
    · intro h
      obtain ⟨a, b, c⟩ := cp_write w k h
      exact (contains_event history (writeEvent w k)).2 ⟨wt w k, a, by omega, c⟩
  rw [hguard4, hbi]
  exact exists_congr fun w => by rw [hsl, hw]; tauto

#chain_prove "Read/0/guard.6" by
  chain_prepare keep [seq_length_nonneg, subseq_length, subseq_entry_total, history_rank_zero]
  have hwx : wt x k ≠ 0 := by
    have hv5 : locksHold locks t k = true ∧ x = t ∨ ¬locksHold locks t k = true ∧ wt x k ≠ 0 ∧ ct x ≠ 0 ∧ ct x < bt t := by
      obtain ⟨i0, hi0a, hi0b, hi0c⟩ := (active_or_finalized history t).1 hguard0
      have hbt : bt t ≠ 0 := by
        have := cp_pos_began i0 hi0a (by omega)
        rwa [hi0c] at this
      obtain ⟨hb1, hb2, hb3⟩ := cp_begin t hbt
      obtain ⟨hc1, hc2, hc3⟩ := choose_index history (beginEvent t) ⟨bt t, hb1, by omega, hb3⟩
      have hst : chooseIndex history (beginEvent t) = bt t := by
        have h1 := cp_pos_begin _ hc1 (by omega) (by rw [hc3]; exact (begin_fields t).1)
        rw [hc3, (begin_fields t).2] at h1
        exact h1.symm
      rcases hguard4 with ⟨hl, hx⟩ | ⟨hl, hlen, hx⟩
      · exact Or.inl ⟨hl, hx⟩
      · right
        refine ⟨hl, ?_⟩
        rw [hst] at hlen hx
        obtain ⟨before, hbefore⟩ : ∃ b, b = TLA.TSeq.subSeq history 1 (bt t) := ⟨_, rfl⟩
        rw [← hbefore] at hlen hx
        have hlb : TLA.TSeq.len before = bt t := by
          have := subseq_length history 1 (bt t)
          rw [if_neg (by omega)] at this
          rw [hbefore]; omega
        have hnb : ∀ j, 1 ≤ j → j ≤ bt t → TLA.TSeq.nth before j = TLA.TSeq.nth history j := by
          intro j h1 h2
          rw [hbefore, subseq_entry_total history 1 (bt t) j h1 (by omega)]
          rw [show 1 + j - 1 = j by omega]
        obtain ⟨i, hi1, hi2, hik, hri⟩ := rk_surj (historyRank before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) _ (TLA.TSeq.len before) (seq_length_nonneg before) (history_rank_zero before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (history_rank_keep before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (history_rank_skip before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (TLA.TSeq.len (selectHistory before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k)) hlen (by rw [history_select_length])
        rcases hik with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hkind, hkey, hcont⟩
        · exact absurd h.symm enum_ne_1
        · exact absurd h.symm enum_ne_2
        have he := history_select_entry before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k i hi1 hi2 (Or.inr (Or.inr ⟨rfl, hkind, hkey, hcont⟩))
        have hi2' : i ≤ bt t := by omega
        rw [hri, hnb i hi1 hi2'] at he
        rw [he] at hx
        rw [hnb i hi1 hi2', hx] at hcont
        rw [hnb i hi1 hi2'] at hkind hkey
        obtain ⟨j, hj1, hj2, hj3⟩ := (contains_event before (commitEvent x)).1 hcont
        have hj2' : j ≤ bt t := by omega
        rw [hnb j hj1 hj2'] at hj3
        have hw := cp_pos_write i hi1 (by omega) hkind
        rw [hx, hkey] at hw
        have hc := cp_pos_commit j hj1 (by omega) (by rw [hj3]; exact (commit_fields x).1)
        rw [hj3, (commit_fields x).2] at hc
        have hne : j ≠ bt t := by
          intro h
          rw [h, hb3] at hj3
          have := congrArg eventKind hj3
          rw [(begin_fields t).1, (commit_fields x).1] at this
          exact enum_ne_3 this
        refine ⟨by omega, by omega, by omega⟩
    rcases hv5 with ⟨hl, hxt⟩ | ⟨_, h, _⟩
    · rw [hxt]; exact cp_lock_written t k hl
    · exact h
  have hct : ∀ T, containsEvent history (commitEvent T) = true ↔ ct T ≠ 0 := by
    intro T
    constructor
    · intro h
      obtain ⟨i, h1, h2, h3⟩ := (contains_event history (commitEvent T)).1 h
      have h4 := cp_pos_commit i h1 (by omega) (by rw [h3]; exact (commit_fields T).1)
      rw [h3, (commit_fields T).2] at h4
      omega
    · intro h
      obtain ⟨a, b, c⟩ := cp_commit T h
      exact (contains_event history (commitEvent T)).2 ⟨ct T, a, by omega, c⟩
  obtain ⟨hw1, hw2, hw3⟩ := cp_write x k hwx
  have hbwk : ∀ y, wt y k ≠ 0 → (1 ≤ wt y k ∧ wt y k ≤ TLA.TSeq.len history ∧ TLA.TSeq.nth history (wt y k) = writeEvent y k) := by
    intro y hy
    obtain ⟨a, b, c⟩ := cp_write y k hy
    exact ⟨a, by omega, c⟩
  have hw2' : wt x k ≤ TLA.TSeq.len history := by omega
  have F0 := history_rank_zero history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F1 := history_rank_keep history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F2 := history_rank_skip history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F3 := history_select_entry history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F4 := history_select_length history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have hmono := rk_mono _ _ _ F1 F2
  have hstrict := rk_strict _ _ _ F1 F2
  have hnonneg := rk_nonneg _ _ _ F0 F1 F2
  have hsurj := rk_surj _ _ _ (seq_length_nonneg history) F0 F1 F2
  generalize hW : selectHistory history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k = W at F3 F4 hguard5
  generalize hR : historyRank history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k = rank at F0 F1 F2 F3 F4 hmono hstrict hnonneg hsurj
  have hkept : ∀ y, wt y k ≠ 0 → TLA.TSeq.nth W (rank (wt y k)) = writeEvent y k := by
    intro y hy
    obtain ⟨a, b, c⟩ := hbwk y hy
    have := F3 (wt y k) a b (Or.inr (Or.inl ⟨rfl, by rw [c]; exact (write_fields y k).1, by rw [c]; exact (write_fields y k).2.2⟩))
    rw [c] at this
    exact this
  have hr1 : 1 ≤ rank (wt x k) ∧ rank (wt x k) ≤ TLA.TSeq.len W := by
    have h1 := F1 (wt x k) hw1 hw2' (Or.inr (Or.inl ⟨rfl, by rw [hw3]; exact (write_fields x k).1, by rw [hw3]; exact (write_fields x k).2.2⟩))
    have h2 := hnonneg (wt x k - 1) (by omega) (by omega)
    have h3 := hmono (wt x k) (TLA.TSeq.len history) (by omega) hw2' le_rfl
    omega
  have hidx : chooseIndex W (writeEvent x k) = rank (wt x k) := by
    obtain ⟨c1, c2, c3⟩ := choose_index W (writeEvent x k) ⟨rank (wt x k), hr1.1, hr1.2, hkept x hwx⟩
    obtain ⟨j, hj1, hj2, hjk, hjr⟩ := hsurj (chooseIndex W (writeEvent x k)) c1 (by omega)
    have hthis := F3 j hj1 hj2 hjk
    rw [hjr, c3] at hthis
    rcases hjk with ⟨h, _⟩ | ⟨_, hkind, hkey⟩ | ⟨h, _⟩
    · exact absurd h.symm enum_ne_0
    · have hwj := cp_pos_write j hj1 (by omega) hkind
      rw [← hthis, (write_fields x k).2.1, (write_fields x k).2.2] at hwj
      rw [hwj]
      exact hjr.symm
    · exact absurd h enum_ne_2
  have L1 : ∀ y, TLA.TSeq.len W = TLA.TSeq.len W → (activeOrFinalized (TLA.TSeq.subSeq W (chooseIndex W (writeEvent x k) + 1) (TLA.TSeq.len W)) y = true ↔ (wt y k ≠ 0 ∧ wt x k < wt y k)) := by
    intro y _
    rw [hidx, active_or_finalized]
    have hlenN : TLA.TSeq.len (TLA.TSeq.subSeq W (rank (wt x k) + 1) (TLA.TSeq.len W)) = TLA.TSeq.len W - rank (wt x k) := by
      rw [subseq_length]
      split_ifs <;> omega
    constructor
    · rintro ⟨p, hp1, hp2, hp3⟩
      rw [subseq_entry_total W _ _ p hp1 (by omega)] at hp3
      obtain ⟨j, hj1, hj2, hjk, hjr⟩ := hsurj (rank (wt x k) + 1 + p - 1) (by omega) (by omega)
      have hthis := F3 j hj1 hj2 hjk
      rw [hjr] at hthis
      rw [hthis] at hp3
      rcases hjk with ⟨h, _⟩ | ⟨_, hkind, hkey⟩ | ⟨h, _⟩
      · exact absurd h.symm enum_ne_0
      · have hev := (event_rebuild (TLA.TSeq.nth history j)).2.2.2.2 hkind
        have hwj := cp_pos_write j hj1 (by omega) hkind
        rw [hp3, hkey] at hwj
        refine ⟨by omega, ?_⟩
        by_contra hlt
        have := hmono j (wt x k) (by omega) (by omega) hw2'
        omega
      · exact absurd h enum_ne_2
    · rintro ⟨hy, hlt⟩
      obtain ⟨b1, b2, b3⟩ := hbwk y hy
      have hs1 := hstrict (wt x k) (wt y k) (by omega) hlt b2 (Or.inr (Or.inl ⟨rfl, by rw [b3]; exact (write_fields y k).1, by rw [b3]; exact (write_fields y k).2.2⟩))
      have hm1 := hmono (wt y k) (TLA.TSeq.len history) (by omega) b2 le_rfl
      refine ⟨rank (wt y k) - rank (wt x k), by omega, by omega, ?_⟩
      rw [subseq_entry_total W _ _ _ (by omega) (by omega)]
      rw [show rank (wt x k) + 1 + (rank (wt y k) - rank (wt x k)) - 1 = rank (wt y k) by omega, hkept y hy, (write_fields y k).2.1]
  rw [hguard5]
  exact exists_congr fun y => and_congr (L1 y rfl) (and_congr (hct y) Iff.rfl)

#chain_prove "StartWriteMayBlock/5/guard.7" by
  chain_prepare
  have hbtt : bt t ≠ 0 := by
    obtain ⟨i, h1, h2, h3⟩ := (active_or_finalized history t).1 hguard0
    have := cp_pos_began i h1 (by omega)
    rw [h3] at this
    exact this
  have hct : ∀ T, containsEvent history (commitEvent T) = true ↔ ct T ≠ 0 := by
    intro T
    constructor
    · intro h
      obtain ⟨i, h1, h2, h3⟩ := (contains_event history (commitEvent T)).1 h
      have h4 := cp_pos_commit i h1 (by omega) (by rw [h3]; exact (commit_fields T).1)
      rw [h3, (commit_fields T).2] at h4
      omega
    · intro h
      obtain ⟨a, b, c⟩ := cp_commit T h
      exact (contains_event history (commitEvent T)).2 ⟨ct T, a, by omega, c⟩
  have hci : ∀ T, ct T ≠ 0 → chooseIndex history (commitEvent T) = ct T := by
    intro T h
    obtain ⟨a, b, c⟩ := cp_commit T h
    obtain ⟨a2, b2, c2⟩ := choose_index history (commitEvent T) ⟨ct T, a, by omega, c⟩
    have h4 := cp_pos_commit (chooseIndex history (commitEvent T)) a2 (by omega) (by rw [c2]; exact (commit_fields T).1)
    rw [c2, (commit_fields T).2] at h4
    exact h4.symm
  have hbc : containsEvent history (beginEvent t) = true := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    exact (contains_event history (beginEvent t)).2 ⟨bt t, a, by omega, c⟩
  have hbi : chooseIndex history (beginEvent t) = bt t := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    obtain ⟨a2, b2, c2⟩ := choose_index history (beginEvent t) ⟨bt t, a, by omega, c⟩
    have h4 := cp_pos_begin (chooseIndex history (beginEvent t)) a2 (by omega) (by rw [c2]; exact (begin_fields t).1)
    rw [c2, (begin_fields t).2] at h4
    exact h4.symm
  have hconc : ∀ o, (¬containsEvent history (commitEvent o) = true ∨ (if containsEvent history (commitEvent o) = true then chooseIndex history (commitEvent o) else -1) > (if containsEvent history (beginEvent t) = true then chooseIndex history (beginEvent t) else -1)) ↔ (ct o = 0 ∨ bt t < ct o) := by
    intro o
    rw [if_pos hbc, hbi]
    by_cases h : ct o = 0
    · have hn : ¬ containsEvent history (commitEvent o) = true := fun hc => (hct o).1 hc h
      simp [hn, h]
    · have hc := (hct o).2 h
      rw [if_pos hc, hci o h]
      constructor
      · intro hh
        rcases hh with hh | hh
        · exact absurd hc hh
        · right; omega
      · intro hh
        rcases hh with hh | hh
        · exact absurd hh h
        · right; omega
  rw [hguard6]
  exact exists_congr fun o => and_congr_right fun _ => and_congr_right fun _ => hconc o

#chain_prove "StartWriteMayBlock/5/guard.8" by
  chain_prepare
  have hbtt : bt t ≠ 0 := by
    obtain ⟨i, h1, h2, h3⟩ := (active_or_finalized history t).1 hguard0
    have := cp_pos_began i h1 (by omega)
    rw [h3] at this
    exact this
  have hct : ∀ T, containsEvent history (commitEvent T) = true ↔ ct T ≠ 0 := by
    intro T
    constructor
    · intro h
      obtain ⟨i, h1, h2, h3⟩ := (contains_event history (commitEvent T)).1 h
      have h4 := cp_pos_commit i h1 (by omega) (by rw [h3]; exact (commit_fields T).1)
      rw [h3, (commit_fields T).2] at h4
      omega
    · intro h
      obtain ⟨a, b, c⟩ := cp_commit T h
      exact (contains_event history (commitEvent T)).2 ⟨ct T, a, by omega, c⟩
  have hci : ∀ T, ct T ≠ 0 → chooseIndex history (commitEvent T) = ct T := by
    intro T h
    obtain ⟨a, b, c⟩ := cp_commit T h
    obtain ⟨a2, b2, c2⟩ := choose_index history (commitEvent T) ⟨ct T, a, by omega, c⟩
    have h4 := cp_pos_commit (chooseIndex history (commitEvent T)) a2 (by omega) (by rw [c2]; exact (commit_fields T).1)
    rw [c2, (commit_fields T).2] at h4
    exact h4.symm
  have hbc : containsEvent history (beginEvent t) = true := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    exact (contains_event history (beginEvent t)).2 ⟨bt t, a, by omega, c⟩
  have hbi : chooseIndex history (beginEvent t) = bt t := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    obtain ⟨a2, b2, c2⟩ := choose_index history (beginEvent t) ⟨bt t, a, by omega, c⟩
    have h4 := cp_pos_begin (chooseIndex history (beginEvent t)) a2 (by omega) (by rw [c2]; exact (begin_fields t).1)
    rw [c2, (begin_fields t).2] at h4
    exact h4.symm
  have hconc : ∀ o, (¬containsEvent history (commitEvent o) = true ∨ (if containsEvent history (commitEvent o) = true then chooseIndex history (commitEvent o) else -1) > (if containsEvent history (beginEvent t) = true then chooseIndex history (beginEvent t) else -1)) ↔ (ct o = 0 ∨ bt t < ct o) := by
    intro o
    rw [if_pos hbc, hbi]
    by_cases h : ct o = 0
    · have hn : ¬ containsEvent history (commitEvent o) = true := fun hc => (hct o).1 hc h
      simp [hn, h]
    · have hc := (hct o).2 h
      rw [if_pos hc, hci o h]
      constructor
      · intro hh
        rcases hh with hh | hh
        · exact absurd hc hh
        · right; omega
      · intro hh
        rcases hh with hh | hh
        · exact absurd hh h
        · right; omega
  rw [hguard7]
  exact exists_congr fun o => and_congr (and_congr_right fun _ => and_congr_right fun _ => hconc o) (or_congr_left (hct o))

#chain_prove "StartWriteMayBlock/4/guard.7" by
  chain_prepare
  have hbtt : bt t ≠ 0 := by
    obtain ⟨i, h1, h2, h3⟩ := (active_or_finalized history t).1 hguard0
    have := cp_pos_began i h1 (by omega)
    rw [h3] at this
    exact this
  have hct : ∀ T, containsEvent history (commitEvent T) = true ↔ ct T ≠ 0 := by
    intro T
    constructor
    · intro h
      obtain ⟨i, h1, h2, h3⟩ := (contains_event history (commitEvent T)).1 h
      have h4 := cp_pos_commit i h1 (by omega) (by rw [h3]; exact (commit_fields T).1)
      rw [h3, (commit_fields T).2] at h4
      omega
    · intro h
      obtain ⟨a, b, c⟩ := cp_commit T h
      exact (contains_event history (commitEvent T)).2 ⟨ct T, a, by omega, c⟩
  have hci : ∀ T, ct T ≠ 0 → chooseIndex history (commitEvent T) = ct T := by
    intro T h
    obtain ⟨a, b, c⟩ := cp_commit T h
    obtain ⟨a2, b2, c2⟩ := choose_index history (commitEvent T) ⟨ct T, a, by omega, c⟩
    have h4 := cp_pos_commit (chooseIndex history (commitEvent T)) a2 (by omega) (by rw [c2]; exact (commit_fields T).1)
    rw [c2, (commit_fields T).2] at h4
    exact h4.symm
  have hbc : containsEvent history (beginEvent t) = true := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    exact (contains_event history (beginEvent t)).2 ⟨bt t, a, by omega, c⟩
  have hbi : chooseIndex history (beginEvent t) = bt t := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    obtain ⟨a2, b2, c2⟩ := choose_index history (beginEvent t) ⟨bt t, a, by omega, c⟩
    have h4 := cp_pos_begin (chooseIndex history (beginEvent t)) a2 (by omega) (by rw [c2]; exact (begin_fields t).1)
    rw [c2, (begin_fields t).2] at h4
    exact h4.symm
  have hconc : ∀ o, (¬containsEvent history (commitEvent o) = true ∨ (if containsEvent history (commitEvent o) = true then chooseIndex history (commitEvent o) else -1) > (if containsEvent history (beginEvent t) = true then chooseIndex history (beginEvent t) else -1)) ↔ (ct o = 0 ∨ bt t < ct o) := by
    intro o
    rw [if_pos hbc, hbi]
    by_cases h : ct o = 0
    · have hn : ¬ containsEvent history (commitEvent o) = true := fun hc => (hct o).1 hc h
      simp [hn, h]
    · have hc := (hct o).2 h
      rw [if_pos hc, hci o h]
      constructor
      · intro hh
        rcases hh with hh | hh
        · exact absurd hc hh
        · right; omega
      · intro hh
        rcases hh with hh | hh
        · exact absurd hh h
        · right; omega
  rw [hguard6]
  exact exists_congr fun o => and_congr_right fun _ => and_congr_right fun _ => hconc o

#chain_prove "Read/1/guard.6" by
  chain_prepare keep [seq_length_nonneg, subseq_length, subseq_entry_total, history_rank_zero]
  have hwx : wt x k ≠ 0 := by
    have hv5 : locksHold locks t k = true ∧ x = t ∨ ¬locksHold locks t k = true ∧ wt x k ≠ 0 ∧ ct x ≠ 0 ∧ ct x < bt t := by
      obtain ⟨i0, hi0a, hi0b, hi0c⟩ := (active_or_finalized history t).1 hguard0
      have hbt : bt t ≠ 0 := by
        have := cp_pos_began i0 hi0a (by omega)
        rwa [hi0c] at this
      obtain ⟨hb1, hb2, hb3⟩ := cp_begin t hbt
      obtain ⟨hc1, hc2, hc3⟩ := choose_index history (beginEvent t) ⟨bt t, hb1, by omega, hb3⟩
      have hst : chooseIndex history (beginEvent t) = bt t := by
        have h1 := cp_pos_begin _ hc1 (by omega) (by rw [hc3]; exact (begin_fields t).1)
        rw [hc3, (begin_fields t).2] at h1
        exact h1.symm
      rcases hguard4 with ⟨hl, hx⟩ | ⟨hl, hlen, hx⟩
      · exact Or.inl ⟨hl, hx⟩
      · right
        refine ⟨hl, ?_⟩
        rw [hst] at hlen hx
        obtain ⟨before, hbefore⟩ : ∃ b, b = TLA.TSeq.subSeq history 1 (bt t) := ⟨_, rfl⟩
        rw [← hbefore] at hlen hx
        have hlb : TLA.TSeq.len before = bt t := by
          have := subseq_length history 1 (bt t)
          rw [if_neg (by omega)] at this
          rw [hbefore]; omega
        have hnb : ∀ j, 1 ≤ j → j ≤ bt t → TLA.TSeq.nth before j = TLA.TSeq.nth history j := by
          intro j h1 h2
          rw [hbefore, subseq_entry_total history 1 (bt t) j h1 (by omega)]
          rw [show 1 + j - 1 = j by omega]
        obtain ⟨i, hi1, hi2, hik, hri⟩ := rk_surj (historyRank before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) _ (TLA.TSeq.len before) (seq_length_nonneg before) (history_rank_zero before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (history_rank_keep before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (history_rank_skip before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (TLA.TSeq.len (selectHistory before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k)) hlen (by rw [history_select_length])
        rcases hik with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hkind, hkey, hcont⟩
        · exact absurd h.symm enum_ne_1
        · exact absurd h.symm enum_ne_2
        have he := history_select_entry before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k i hi1 hi2 (Or.inr (Or.inr ⟨rfl, hkind, hkey, hcont⟩))
        have hi2' : i ≤ bt t := by omega
        rw [hri, hnb i hi1 hi2'] at he
        rw [he] at hx
        rw [hnb i hi1 hi2', hx] at hcont
        rw [hnb i hi1 hi2'] at hkind hkey
        obtain ⟨j, hj1, hj2, hj3⟩ := (contains_event before (commitEvent x)).1 hcont
        have hj2' : j ≤ bt t := by omega
        rw [hnb j hj1 hj2'] at hj3
        have hw := cp_pos_write i hi1 (by omega) hkind
        rw [hx, hkey] at hw
        have hc := cp_pos_commit j hj1 (by omega) (by rw [hj3]; exact (commit_fields x).1)
        rw [hj3, (commit_fields x).2] at hc
        have hne : j ≠ bt t := by
          intro h
          rw [h, hb3] at hj3
          have := congrArg eventKind hj3
          rw [(begin_fields t).1, (commit_fields x).1] at this
          exact enum_ne_3 this
        refine ⟨by omega, by omega, by omega⟩
    rcases hv5 with ⟨hl, hxt⟩ | ⟨_, h, _⟩
    · rw [hxt]; exact cp_lock_written t k hl
    · exact h
  have hct : ∀ T, containsEvent history (commitEvent T) = true ↔ ct T ≠ 0 := by
    intro T
    constructor
    · intro h
      obtain ⟨i, h1, h2, h3⟩ := (contains_event history (commitEvent T)).1 h
      have h4 := cp_pos_commit i h1 (by omega) (by rw [h3]; exact (commit_fields T).1)
      rw [h3, (commit_fields T).2] at h4
      omega
    · intro h
      obtain ⟨a, b, c⟩ := cp_commit T h
      exact (contains_event history (commitEvent T)).2 ⟨ct T, a, by omega, c⟩
  obtain ⟨hw1, hw2, hw3⟩ := cp_write x k hwx
  have hbwk : ∀ y, wt y k ≠ 0 → (1 ≤ wt y k ∧ wt y k ≤ TLA.TSeq.len history ∧ TLA.TSeq.nth history (wt y k) = writeEvent y k) := by
    intro y hy
    obtain ⟨a, b, c⟩ := cp_write y k hy
    exact ⟨a, by omega, c⟩
  have hw2' : wt x k ≤ TLA.TSeq.len history := by omega
  have F0 := history_rank_zero history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F1 := history_rank_keep history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F2 := history_rank_skip history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F3 := history_select_entry history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F4 := history_select_length history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have hmono := rk_mono _ _ _ F1 F2
  have hstrict := rk_strict _ _ _ F1 F2
  have hnonneg := rk_nonneg _ _ _ F0 F1 F2
  have hsurj := rk_surj _ _ _ (seq_length_nonneg history) F0 F1 F2
  generalize hW : selectHistory history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k = W at F3 F4 hguard5
  generalize hR : historyRank history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k = rank at F0 F1 F2 F3 F4 hmono hstrict hnonneg hsurj
  have hkept : ∀ y, wt y k ≠ 0 → TLA.TSeq.nth W (rank (wt y k)) = writeEvent y k := by
    intro y hy
    obtain ⟨a, b, c⟩ := hbwk y hy
    have := F3 (wt y k) a b (Or.inr (Or.inl ⟨rfl, by rw [c]; exact (write_fields y k).1, by rw [c]; exact (write_fields y k).2.2⟩))
    rw [c] at this
    exact this
  have hr1 : 1 ≤ rank (wt x k) ∧ rank (wt x k) ≤ TLA.TSeq.len W := by
    have h1 := F1 (wt x k) hw1 hw2' (Or.inr (Or.inl ⟨rfl, by rw [hw3]; exact (write_fields x k).1, by rw [hw3]; exact (write_fields x k).2.2⟩))
    have h2 := hnonneg (wt x k - 1) (by omega) (by omega)
    have h3 := hmono (wt x k) (TLA.TSeq.len history) (by omega) hw2' le_rfl
    omega
  have hidx : chooseIndex W (writeEvent x k) = rank (wt x k) := by
    obtain ⟨c1, c2, c3⟩ := choose_index W (writeEvent x k) ⟨rank (wt x k), hr1.1, hr1.2, hkept x hwx⟩
    obtain ⟨j, hj1, hj2, hjk, hjr⟩ := hsurj (chooseIndex W (writeEvent x k)) c1 (by omega)
    have hthis := F3 j hj1 hj2 hjk
    rw [hjr, c3] at hthis
    rcases hjk with ⟨h, _⟩ | ⟨_, hkind, hkey⟩ | ⟨h, _⟩
    · exact absurd h.symm enum_ne_0
    · have hwj := cp_pos_write j hj1 (by omega) hkind
      rw [← hthis, (write_fields x k).2.1, (write_fields x k).2.2] at hwj
      rw [hwj]
      exact hjr.symm
    · exact absurd h enum_ne_2
  have L1 : ∀ y, TLA.TSeq.len W = TLA.TSeq.len W → (activeOrFinalized (TLA.TSeq.subSeq W (chooseIndex W (writeEvent x k) + 1) (TLA.TSeq.len W)) y = true ↔ (wt y k ≠ 0 ∧ wt x k < wt y k)) := by
    intro y _
    rw [hidx, active_or_finalized]
    have hlenN : TLA.TSeq.len (TLA.TSeq.subSeq W (rank (wt x k) + 1) (TLA.TSeq.len W)) = TLA.TSeq.len W - rank (wt x k) := by
      rw [subseq_length]
      split_ifs <;> omega
    constructor
    · rintro ⟨p, hp1, hp2, hp3⟩
      rw [subseq_entry_total W _ _ p hp1 (by omega)] at hp3
      obtain ⟨j, hj1, hj2, hjk, hjr⟩ := hsurj (rank (wt x k) + 1 + p - 1) (by omega) (by omega)
      have hthis := F3 j hj1 hj2 hjk
      rw [hjr] at hthis
      rw [hthis] at hp3
      rcases hjk with ⟨h, _⟩ | ⟨_, hkind, hkey⟩ | ⟨h, _⟩
      · exact absurd h.symm enum_ne_0
      · have hev := (event_rebuild (TLA.TSeq.nth history j)).2.2.2.2 hkind
        have hwj := cp_pos_write j hj1 (by omega) hkind
        rw [hp3, hkey] at hwj
        refine ⟨by omega, ?_⟩
        by_contra hlt
        have := hmono j (wt x k) (by omega) (by omega) hw2'
        omega
      · exact absurd h enum_ne_2
    · rintro ⟨hy, hlt⟩
      obtain ⟨b1, b2, b3⟩ := hbwk y hy
      have hs1 := hstrict (wt x k) (wt y k) (by omega) hlt b2 (Or.inr (Or.inl ⟨rfl, by rw [b3]; exact (write_fields y k).1, by rw [b3]; exact (write_fields y k).2.2⟩))
      have hm1 := hmono (wt y k) (TLA.TSeq.len history) (by omega) b2 le_rfl
      refine ⟨rank (wt y k) - rank (wt x k), by omega, by omega, ?_⟩
      rw [subseq_entry_total W _ _ _ (by omega) (by omega)]
      rw [show rank (wt x k) + 1 + (rank (wt y k) - rank (wt x k)) - 1 = rank (wt y k) by omega, hkept y hy, (write_fields y k).2.1]
  rw [hguard5]
  exact exists_congr fun y => and_congr (L1 y rfl) (and_congr (hct y) Iff.rfl)

#chain_prove "StartWriteMayBlock/4/guard.8" by
  chain_prepare
  have hbtt : bt t ≠ 0 := by
    obtain ⟨i, h1, h2, h3⟩ := (active_or_finalized history t).1 hguard0
    have := cp_pos_began i h1 (by omega)
    rw [h3] at this
    exact this
  have hct : ∀ T, containsEvent history (commitEvent T) = true ↔ ct T ≠ 0 := by
    intro T
    constructor
    · intro h
      obtain ⟨i, h1, h2, h3⟩ := (contains_event history (commitEvent T)).1 h
      have h4 := cp_pos_commit i h1 (by omega) (by rw [h3]; exact (commit_fields T).1)
      rw [h3, (commit_fields T).2] at h4
      omega
    · intro h
      obtain ⟨a, b, c⟩ := cp_commit T h
      exact (contains_event history (commitEvent T)).2 ⟨ct T, a, by omega, c⟩
  have hci : ∀ T, ct T ≠ 0 → chooseIndex history (commitEvent T) = ct T := by
    intro T h
    obtain ⟨a, b, c⟩ := cp_commit T h
    obtain ⟨a2, b2, c2⟩ := choose_index history (commitEvent T) ⟨ct T, a, by omega, c⟩
    have h4 := cp_pos_commit (chooseIndex history (commitEvent T)) a2 (by omega) (by rw [c2]; exact (commit_fields T).1)
    rw [c2, (commit_fields T).2] at h4
    exact h4.symm
  have hbc : containsEvent history (beginEvent t) = true := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    exact (contains_event history (beginEvent t)).2 ⟨bt t, a, by omega, c⟩
  have hbi : chooseIndex history (beginEvent t) = bt t := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    obtain ⟨a2, b2, c2⟩ := choose_index history (beginEvent t) ⟨bt t, a, by omega, c⟩
    have h4 := cp_pos_begin (chooseIndex history (beginEvent t)) a2 (by omega) (by rw [c2]; exact (begin_fields t).1)
    rw [c2, (begin_fields t).2] at h4
    exact h4.symm
  have hconc : ∀ o, (¬containsEvent history (commitEvent o) = true ∨ (if containsEvent history (commitEvent o) = true then chooseIndex history (commitEvent o) else -1) > (if containsEvent history (beginEvent t) = true then chooseIndex history (beginEvent t) else -1)) ↔ (ct o = 0 ∨ bt t < ct o) := by
    intro o
    rw [if_pos hbc, hbi]
    by_cases h : ct o = 0
    · have hn : ¬ containsEvent history (commitEvent o) = true := fun hc => (hct o).1 hc h
      simp [hn, h]
    · have hc := (hct o).2 h
      rw [if_pos hc, hci o h]
      constructor
      · intro hh
        rcases hh with hh | hh
        · exact absurd hc hh
        · right; omega
      · intro hh
        rcases hh with hh | hh
        · exact absurd hh h
        · right; omega
  rw [hguard7]
  exact exists_congr fun o => and_congr (and_congr_right fun _ => and_congr_right fun _ => hconc o) (or_congr_left (hct o))

#chain_prove "StartWriteMayBlock/5/field.outConflict" by
  chain_prepare
  have hbtt : bt t ≠ 0 := by
    obtain ⟨i, h1, h2, h3⟩ := (active_or_finalized history t).1 hguard0
    have := cp_pos_began i h1 (by omega)
    rw [h3] at this
    exact this
  have hct : ∀ T, containsEvent history (commitEvent T) = true ↔ ct T ≠ 0 := by
    intro T
    constructor
    · intro h
      obtain ⟨i, h1, h2, h3⟩ := (contains_event history (commitEvent T)).1 h
      have h4 := cp_pos_commit i h1 (by omega) (by rw [h3]; exact (commit_fields T).1)
      rw [h3, (commit_fields T).2] at h4
      omega
    · intro h
      obtain ⟨a, b, c⟩ := cp_commit T h
      exact (contains_event history (commitEvent T)).2 ⟨ct T, a, by omega, c⟩
  have hci : ∀ T, ct T ≠ 0 → chooseIndex history (commitEvent T) = ct T := by
    intro T h
    obtain ⟨a, b, c⟩ := cp_commit T h
    obtain ⟨a2, b2, c2⟩ := choose_index history (commitEvent T) ⟨ct T, a, by omega, c⟩
    have h4 := cp_pos_commit (chooseIndex history (commitEvent T)) a2 (by omega) (by rw [c2]; exact (commit_fields T).1)
    rw [c2, (commit_fields T).2] at h4
    exact h4.symm
  have hbc : containsEvent history (beginEvent t) = true := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    exact (contains_event history (beginEvent t)).2 ⟨bt t, a, by omega, c⟩
  have hbi : chooseIndex history (beginEvent t) = bt t := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    obtain ⟨a2, b2, c2⟩ := choose_index history (beginEvent t) ⟨bt t, a, by omega, c⟩
    have h4 := cp_pos_begin (chooseIndex history (beginEvent t)) a2 (by omega) (by rw [c2]; exact (begin_fields t).1)
    rw [c2, (begin_fields t).2] at h4
    exact h4.symm
  have hconc : ∀ o, (¬containsEvent history (commitEvent o) = true ∨ (if containsEvent history (commitEvent o) = true then chooseIndex history (commitEvent o) else -1) > (if containsEvent history (beginEvent t) = true then chooseIndex history (beginEvent t) else -1)) ↔ (ct o = 0 ∨ bt t < ct o) := by
    intro o
    rw [if_pos hbc, hbi]
    by_cases h : ct o = 0
    · have hn : ¬ containsEvent history (commitEvent o) = true := fun hc => (hct o).1 hc h
      simp [hn, h]
    · have hc := (hct o).2 h
      rw [if_pos hc, hci o h]
      constructor
      · intro hh
        rcases hh with hh | hh
        · exact absurd hc hh
        · right; omega
      · intro hh
        rcases hh with hh | hh
        · exact absurd hh h
        · right; omega
  simp only [hconc x_4]

#chain_prove "Read/1/guard.7" by
  chain_prepare keep [seq_length_nonneg, subseq_length, subseq_entry_total, history_rank_zero]
  have hwx : wt x k ≠ 0 := by
    have hv5 : locksHold locks t k = true ∧ x = t ∨ ¬locksHold locks t k = true ∧ wt x k ≠ 0 ∧ ct x ≠ 0 ∧ ct x < bt t := by
      obtain ⟨i0, hi0a, hi0b, hi0c⟩ := (active_or_finalized history t).1 hguard0
      have hbt : bt t ≠ 0 := by
        have := cp_pos_began i0 hi0a (by omega)
        rwa [hi0c] at this
      obtain ⟨hb1, hb2, hb3⟩ := cp_begin t hbt
      obtain ⟨hc1, hc2, hc3⟩ := choose_index history (beginEvent t) ⟨bt t, hb1, by omega, hb3⟩
      have hst : chooseIndex history (beginEvent t) = bt t := by
        have h1 := cp_pos_begin _ hc1 (by omega) (by rw [hc3]; exact (begin_fields t).1)
        rw [hc3, (begin_fields t).2] at h1
        exact h1.symm
      rcases hguard4 with ⟨hl, hx⟩ | ⟨hl, hlen, hx⟩
      · exact Or.inl ⟨hl, hx⟩
      · right
        refine ⟨hl, ?_⟩
        rw [hst] at hlen hx
        obtain ⟨before, hbefore⟩ : ∃ b, b = TLA.TSeq.subSeq history 1 (bt t) := ⟨_, rfl⟩
        rw [← hbefore] at hlen hx
        have hlb : TLA.TSeq.len before = bt t := by
          have := subseq_length history 1 (bt t)
          rw [if_neg (by omega)] at this
          rw [hbefore]; omega
        have hnb : ∀ j, 1 ≤ j → j ≤ bt t → TLA.TSeq.nth before j = TLA.TSeq.nth history j := by
          intro j h1 h2
          rw [hbefore, subseq_entry_total history 1 (bt t) j h1 (by omega)]
          rw [show 1 + j - 1 = j by omega]
        obtain ⟨i, hi1, hi2, hik, hri⟩ := rk_surj (historyRank before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) _ (TLA.TSeq.len before) (seq_length_nonneg before) (history_rank_zero before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (history_rank_keep before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (history_rank_skip before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (TLA.TSeq.len (selectHistory before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k)) hlen (by rw [history_select_length])
        rcases hik with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hkind, hkey, hcont⟩
        · exact absurd h.symm enum_ne_1
        · exact absurd h.symm enum_ne_2
        have he := history_select_entry before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k i hi1 hi2 (Or.inr (Or.inr ⟨rfl, hkind, hkey, hcont⟩))
        have hi2' : i ≤ bt t := by omega
        rw [hri, hnb i hi1 hi2'] at he
        rw [he] at hx
        rw [hnb i hi1 hi2', hx] at hcont
        rw [hnb i hi1 hi2'] at hkind hkey
        obtain ⟨j, hj1, hj2, hj3⟩ := (contains_event before (commitEvent x)).1 hcont
        have hj2' : j ≤ bt t := by omega
        rw [hnb j hj1 hj2'] at hj3
        have hw := cp_pos_write i hi1 (by omega) hkind
        rw [hx, hkey] at hw
        have hc := cp_pos_commit j hj1 (by omega) (by rw [hj3]; exact (commit_fields x).1)
        rw [hj3, (commit_fields x).2] at hc
        have hne : j ≠ bt t := by
          intro h
          rw [h, hb3] at hj3
          have := congrArg eventKind hj3
          rw [(begin_fields t).1, (commit_fields x).1] at this
          exact enum_ne_3 this
        refine ⟨by omega, by omega, by omega⟩
    rcases hv5 with ⟨hl, hxt⟩ | ⟨_, h, _⟩
    · rw [hxt]; exact cp_lock_written t k hl
    · exact h
  obtain ⟨hw1, hw2, hw3⟩ := cp_write x k hwx
  have hbwk : ∀ y, wt y k ≠ 0 → (1 ≤ wt y k ∧ wt y k ≤ TLA.TSeq.len history ∧ TLA.TSeq.nth history (wt y k) = writeEvent y k) := by
    intro y hy
    obtain ⟨a, b, c⟩ := cp_write y k hy
    exact ⟨a, by omega, c⟩
  have hw2' : wt x k ≤ TLA.TSeq.len history := by omega
  have F0 := history_rank_zero history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F1 := history_rank_keep history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F2 := history_rank_skip history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F3 := history_select_entry history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F4 := history_select_length history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have hmono := rk_mono _ _ _ F1 F2
  have hstrict := rk_strict _ _ _ F1 F2
  have hnonneg := rk_nonneg _ _ _ F0 F1 F2
  have hsurj := rk_surj _ _ _ (seq_length_nonneg history) F0 F1 F2
  generalize hW : selectHistory history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k = W at F3 F4 hguard6
  generalize hR : historyRank history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k = rank at F0 F1 F2 F3 F4 hmono hstrict hnonneg hsurj
  have hkept : ∀ y, wt y k ≠ 0 → TLA.TSeq.nth W (rank (wt y k)) = writeEvent y k := by
    intro y hy
    obtain ⟨a, b, c⟩ := hbwk y hy
    have := F3 (wt y k) a b (Or.inr (Or.inl ⟨rfl, by rw [c]; exact (write_fields y k).1, by rw [c]; exact (write_fields y k).2.2⟩))
    rw [c] at this
    exact this
  have hr1 : 1 ≤ rank (wt x k) ∧ rank (wt x k) ≤ TLA.TSeq.len W := by
    have h1 := F1 (wt x k) hw1 hw2' (Or.inr (Or.inl ⟨rfl, by rw [hw3]; exact (write_fields x k).1, by rw [hw3]; exact (write_fields x k).2.2⟩))
    have h2 := hnonneg (wt x k - 1) (by omega) (by omega)
    have h3 := hmono (wt x k) (TLA.TSeq.len history) (by omega) hw2' le_rfl
    omega
  have hidx : chooseIndex W (writeEvent x k) = rank (wt x k) := by
    obtain ⟨c1, c2, c3⟩ := choose_index W (writeEvent x k) ⟨rank (wt x k), hr1.1, hr1.2, hkept x hwx⟩
    obtain ⟨j, hj1, hj2, hjk, hjr⟩ := hsurj (chooseIndex W (writeEvent x k)) c1 (by omega)
    have hthis := F3 j hj1 hj2 hjk
    rw [hjr, c3] at hthis
    rcases hjk with ⟨h, _⟩ | ⟨_, hkind, hkey⟩ | ⟨h, _⟩
    · exact absurd h.symm enum_ne_0
    · have hwj := cp_pos_write j hj1 (by omega) hkind
      rw [← hthis, (write_fields x k).2.1, (write_fields x k).2.2] at hwj
      rw [hwj]
      exact hjr.symm
    · exact absurd h enum_ne_2
  have L1 : ∀ y, TLA.TSeq.len W = TLA.TSeq.len W → (activeOrFinalized (TLA.TSeq.subSeq W (chooseIndex W (writeEvent x k) + 1) (TLA.TSeq.len W)) y = true ↔ (wt y k ≠ 0 ∧ wt x k < wt y k)) := by
    intro y _
    rw [hidx, active_or_finalized]
    have hlenN : TLA.TSeq.len (TLA.TSeq.subSeq W (rank (wt x k) + 1) (TLA.TSeq.len W)) = TLA.TSeq.len W - rank (wt x k) := by
      rw [subseq_length]
      split_ifs <;> omega
    constructor
    · rintro ⟨p, hp1, hp2, hp3⟩
      rw [subseq_entry_total W _ _ p hp1 (by omega)] at hp3
      obtain ⟨j, hj1, hj2, hjk, hjr⟩ := hsurj (rank (wt x k) + 1 + p - 1) (by omega) (by omega)
      have hthis := F3 j hj1 hj2 hjk
      rw [hjr] at hthis
      rw [hthis] at hp3
      rcases hjk with ⟨h, _⟩ | ⟨_, hkind, hkey⟩ | ⟨h, _⟩
      · exact absurd h.symm enum_ne_0
      · have hev := (event_rebuild (TLA.TSeq.nth history j)).2.2.2.2 hkind
        have hwj := cp_pos_write j hj1 (by omega) hkind
        rw [hp3, hkey] at hwj
        refine ⟨by omega, ?_⟩
        by_contra hlt
        have := hmono j (wt x k) (by omega) (by omega) hw2'
        omega
      · exact absurd h enum_ne_2
    · rintro ⟨hy, hlt⟩
      obtain ⟨b1, b2, b3⟩ := hbwk y hy
      have hs1 := hstrict (wt x k) (wt y k) (by omega) hlt b2 (Or.inr (Or.inl ⟨rfl, by rw [b3]; exact (write_fields y k).1, by rw [b3]; exact (write_fields y k).2.2⟩))
      have hm1 := hmono (wt y k) (TLA.TSeq.len history) (by omega) b2 le_rfl
      refine ⟨rank (wt y k) - rank (wt x k), by omega, by omega, ?_⟩
      rw [subseq_entry_total W _ _ _ (by omega) (by omega)]
      rw [show rank (wt x k) + 1 + (rank (wt y k) - rank (wt x k)) - 1 = rank (wt y k) by omega, hkept y hy, (write_fields y k).2.1]
  rw [hguard6]
  exact or_congr (exists_congr fun y => L1 y rfl) Iff.rfl

#chain_prove "FinishBlockedWrite/0/guard.2" by
  chain_prepare
  have hbtt : bt t ≠ 0 := (cp_wait_active t hguard0).1
  have hct : ∀ T, containsEvent history (commitEvent T) = true ↔ ct T ≠ 0 := by
    intro T
    constructor
    · intro h
      obtain ⟨i, h1, h2, h3⟩ := (contains_event history (commitEvent T)).1 h
      have h4 := cp_pos_commit i h1 (by omega) (by rw [h3]; exact (commit_fields T).1)
      rw [h3, (commit_fields T).2] at h4
      omega
    · intro h
      obtain ⟨a, b, c⟩ := cp_commit T h
      exact (contains_event history (commitEvent T)).2 ⟨ct T, a, by omega, c⟩
  have hci : ∀ T, ct T ≠ 0 → chooseIndex history (commitEvent T) = ct T := by
    intro T h
    obtain ⟨a, b, c⟩ := cp_commit T h
    obtain ⟨a2, b2, c2⟩ := choose_index history (commitEvent T) ⟨ct T, a, by omega, c⟩
    have h4 := cp_pos_commit (chooseIndex history (commitEvent T)) a2 (by omega) (by rw [c2]; exact (commit_fields T).1)
    rw [c2, (commit_fields T).2] at h4
    exact h4.symm
  have hbc : containsEvent history (beginEvent t) = true := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    exact (contains_event history (beginEvent t)).2 ⟨bt t, a, by omega, c⟩
  have hbi : chooseIndex history (beginEvent t) = bt t := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    obtain ⟨a2, b2, c2⟩ := choose_index history (beginEvent t) ⟨bt t, a, by omega, c⟩
    have h4 := cp_pos_begin (chooseIndex history (beginEvent t)) a2 (by omega) (by rw [c2]; exact (begin_fields t).1)
    rw [c2, (begin_fields t).2] at h4
    exact h4.symm
  have hconc : ∀ o, (¬containsEvent history (commitEvent o) = true ∨ (if containsEvent history (commitEvent o) = true then chooseIndex history (commitEvent o) else -1) > (if containsEvent history (beginEvent t) = true then chooseIndex history (beginEvent t) else -1)) ↔ (ct o = 0 ∨ bt t < ct o) := by
    intro o
    rw [if_pos hbc, hbi]
    by_cases h : ct o = 0
    · have hn : ¬ containsEvent history (commitEvent o) = true := fun hc => (hct o).1 hc h
      simp [hn, h]
    · have hc := (hct o).2 h
      rw [if_pos hc, hci o h]
      constructor
      · intro hh
        rcases hh with hh | hh
        · exact absurd hc hh
        · right; omega
      · intro hh
        rcases hh with hh | hh
        · exact absurd hh h
        · right; omega
  rw [hguard2]
  exact exists_congr fun o => and_congr_right fun _ => and_congr_right fun _ => hconc o

#chain_prove "Read/1/field.inConflict" by
  chain_prepare keep [seq_length_nonneg, subseq_length, subseq_entry_total, history_rank_zero]
  have hwx : wt x k ≠ 0 := by
    have hv5 : locksHold locks t k = true ∧ x = t ∨ ¬locksHold locks t k = true ∧ wt x k ≠ 0 ∧ ct x ≠ 0 ∧ ct x < bt t := by
      obtain ⟨i0, hi0a, hi0b, hi0c⟩ := (active_or_finalized history t).1 hguard0
      have hbt : bt t ≠ 0 := by
        have := cp_pos_began i0 hi0a (by omega)
        rwa [hi0c] at this
      obtain ⟨hb1, hb2, hb3⟩ := cp_begin t hbt
      obtain ⟨hc1, hc2, hc3⟩ := choose_index history (beginEvent t) ⟨bt t, hb1, by omega, hb3⟩
      have hst : chooseIndex history (beginEvent t) = bt t := by
        have h1 := cp_pos_begin _ hc1 (by omega) (by rw [hc3]; exact (begin_fields t).1)
        rw [hc3, (begin_fields t).2] at h1
        exact h1.symm
      rcases hguard4 with ⟨hl, hx⟩ | ⟨hl, hlen, hx⟩
      · exact Or.inl ⟨hl, hx⟩
      · right
        refine ⟨hl, ?_⟩
        rw [hst] at hlen hx
        obtain ⟨before, hbefore⟩ : ∃ b, b = TLA.TSeq.subSeq history 1 (bt t) := ⟨_, rfl⟩
        rw [← hbefore] at hlen hx
        have hlb : TLA.TSeq.len before = bt t := by
          have := subseq_length history 1 (bt t)
          rw [if_neg (by omega)] at this
          rw [hbefore]; omega
        have hnb : ∀ j, 1 ≤ j → j ≤ bt t → TLA.TSeq.nth before j = TLA.TSeq.nth history j := by
          intro j h1 h2
          rw [hbefore, subseq_entry_total history 1 (bt t) j h1 (by omega)]
          rw [show 1 + j - 1 = j by omega]
        obtain ⟨i, hi1, hi2, hik, hri⟩ := rk_surj (historyRank before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) _ (TLA.TSeq.len before) (seq_length_nonneg before) (history_rank_zero before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (history_rank_keep before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (history_rank_skip before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (TLA.TSeq.len (selectHistory before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k)) hlen (by rw [history_select_length])
        rcases hik with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hkind, hkey, hcont⟩
        · exact absurd h.symm enum_ne_1
        · exact absurd h.symm enum_ne_2
        have he := history_select_entry before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k i hi1 hi2 (Or.inr (Or.inr ⟨rfl, hkind, hkey, hcont⟩))
        have hi2' : i ≤ bt t := by omega
        rw [hri, hnb i hi1 hi2'] at he
        rw [he] at hx
        rw [hnb i hi1 hi2', hx] at hcont
        rw [hnb i hi1 hi2'] at hkind hkey
        obtain ⟨j, hj1, hj2, hj3⟩ := (contains_event before (commitEvent x)).1 hcont
        have hj2' : j ≤ bt t := by omega
        rw [hnb j hj1 hj2'] at hj3
        have hw := cp_pos_write i hi1 (by omega) hkind
        rw [hx, hkey] at hw
        have hc := cp_pos_commit j hj1 (by omega) (by rw [hj3]; exact (commit_fields x).1)
        rw [hj3, (commit_fields x).2] at hc
        have hne : j ≠ bt t := by
          intro h
          rw [h, hb3] at hj3
          have := congrArg eventKind hj3
          rw [(begin_fields t).1, (commit_fields x).1] at this
          exact enum_ne_3 this
        refine ⟨by omega, by omega, by omega⟩
    rcases hv5 with ⟨hl, hxt⟩ | ⟨_, h, _⟩
    · rw [hxt]; exact cp_lock_written t k hl
    · exact h
  obtain ⟨hw1, hw2, hw3⟩ := cp_write x k hwx
  have hbwk : ∀ y, wt y k ≠ 0 → (1 ≤ wt y k ∧ wt y k ≤ TLA.TSeq.len history ∧ TLA.TSeq.nth history (wt y k) = writeEvent y k) := by
    intro y hy
    obtain ⟨a, b, c⟩ := cp_write y k hy
    exact ⟨a, by omega, c⟩
  have hw2' : wt x k ≤ TLA.TSeq.len history := by omega
  have F0 := history_rank_zero history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F1 := history_rank_keep history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F2 := history_rank_skip history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F3 := history_select_entry history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F4 := history_select_length history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have hmono := rk_mono _ _ _ F1 F2
  have hstrict := rk_strict _ _ _ F1 F2
  have hnonneg := rk_nonneg _ _ _ F0 F1 F2
  have hsurj := rk_surj _ _ _ (seq_length_nonneg history) F0 F1 F2
  generalize hW : selectHistory history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k = W at F3 F4 ⊢
  generalize hR : historyRank history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k = rank at F0 F1 F2 F3 F4 hmono hstrict hnonneg hsurj
  have hkept : ∀ y, wt y k ≠ 0 → TLA.TSeq.nth W (rank (wt y k)) = writeEvent y k := by
    intro y hy
    obtain ⟨a, b, c⟩ := hbwk y hy
    have := F3 (wt y k) a b (Or.inr (Or.inl ⟨rfl, by rw [c]; exact (write_fields y k).1, by rw [c]; exact (write_fields y k).2.2⟩))
    rw [c] at this
    exact this
  have hr1 : 1 ≤ rank (wt x k) ∧ rank (wt x k) ≤ TLA.TSeq.len W := by
    have h1 := F1 (wt x k) hw1 hw2' (Or.inr (Or.inl ⟨rfl, by rw [hw3]; exact (write_fields x k).1, by rw [hw3]; exact (write_fields x k).2.2⟩))
    have h2 := hnonneg (wt x k - 1) (by omega) (by omega)
    have h3 := hmono (wt x k) (TLA.TSeq.len history) (by omega) hw2' le_rfl
    omega
  have hidx : chooseIndex W (writeEvent x k) = rank (wt x k) := by
    obtain ⟨c1, c2, c3⟩ := choose_index W (writeEvent x k) ⟨rank (wt x k), hr1.1, hr1.2, hkept x hwx⟩
    obtain ⟨j, hj1, hj2, hjk, hjr⟩ := hsurj (chooseIndex W (writeEvent x k)) c1 (by omega)
    have hthis := F3 j hj1 hj2 hjk
    rw [hjr, c3] at hthis
    rcases hjk with ⟨h, _⟩ | ⟨_, hkind, hkey⟩ | ⟨h, _⟩
    · exact absurd h.symm enum_ne_0
    · have hwj := cp_pos_write j hj1 (by omega) hkind
      rw [← hthis, (write_fields x k).2.1, (write_fields x k).2.2] at hwj
      rw [hwj]
      exact hjr.symm
    · exact absurd h enum_ne_2
  have L1 : ∀ y, TLA.TSeq.len W = TLA.TSeq.len W → (activeOrFinalized (TLA.TSeq.subSeq W (chooseIndex W (writeEvent x k) + 1) (TLA.TSeq.len W)) y = true ↔ (wt y k ≠ 0 ∧ wt x k < wt y k)) := by
    intro y _
    rw [hidx, active_or_finalized]
    have hlenN : TLA.TSeq.len (TLA.TSeq.subSeq W (rank (wt x k) + 1) (TLA.TSeq.len W)) = TLA.TSeq.len W - rank (wt x k) := by
      rw [subseq_length]
      split_ifs <;> omega
    constructor
    · rintro ⟨p, hp1, hp2, hp3⟩
      rw [subseq_entry_total W _ _ p hp1 (by omega)] at hp3
      obtain ⟨j, hj1, hj2, hjk, hjr⟩ := hsurj (rank (wt x k) + 1 + p - 1) (by omega) (by omega)
      have hthis := F3 j hj1 hj2 hjk
      rw [hjr] at hthis
      rw [hthis] at hp3
      rcases hjk with ⟨h, _⟩ | ⟨_, hkind, hkey⟩ | ⟨h, _⟩
      · exact absurd h.symm enum_ne_0
      · have hev := (event_rebuild (TLA.TSeq.nth history j)).2.2.2.2 hkind
        have hwj := cp_pos_write j hj1 (by omega) hkind
        rw [hp3, hkey] at hwj
        refine ⟨by omega, ?_⟩
        by_contra hlt
        have := hmono j (wt x k) (by omega) (by omega) hw2'
        omega
      · exact absurd h enum_ne_2
    · rintro ⟨hy, hlt⟩
      obtain ⟨b1, b2, b3⟩ := hbwk y hy
      have hs1 := hstrict (wt x k) (wt y k) (by omega) hlt b2 (Or.inr (Or.inl ⟨rfl, by rw [b3]; exact (write_fields y k).1, by rw [b3]; exact (write_fields y k).2.2⟩))
      have hm1 := hmono (wt y k) (TLA.TSeq.len history) (by omega) b2 le_rfl
      refine ⟨rank (wt y k) - rank (wt x k), by omega, by omega, ?_⟩
      rw [subseq_entry_total W _ _ _ (by omega) (by omega)]
      rw [show rank (wt x k) + 1 + (rank (wt y k) - rank (wt x k)) - 1 = rank (wt y k) by omega, hkept y hy, (write_fields y k).2.1]
  exact if_congr (or_congr (L1 _ rfl).symm Iff.rfl) rfl rfl

#chain_prove "FinishBlockedWrite/0/guard.3" by
  chain_prepare
  have hbtt : bt t ≠ 0 := (cp_wait_active t hguard0).1
  have hct : ∀ T, containsEvent history (commitEvent T) = true ↔ ct T ≠ 0 := by
    intro T
    constructor
    · intro h
      obtain ⟨i, h1, h2, h3⟩ := (contains_event history (commitEvent T)).1 h
      have h4 := cp_pos_commit i h1 (by omega) (by rw [h3]; exact (commit_fields T).1)
      rw [h3, (commit_fields T).2] at h4
      omega
    · intro h
      obtain ⟨a, b, c⟩ := cp_commit T h
      exact (contains_event history (commitEvent T)).2 ⟨ct T, a, by omega, c⟩
  have hci : ∀ T, ct T ≠ 0 → chooseIndex history (commitEvent T) = ct T := by
    intro T h
    obtain ⟨a, b, c⟩ := cp_commit T h
    obtain ⟨a2, b2, c2⟩ := choose_index history (commitEvent T) ⟨ct T, a, by omega, c⟩
    have h4 := cp_pos_commit (chooseIndex history (commitEvent T)) a2 (by omega) (by rw [c2]; exact (commit_fields T).1)
    rw [c2, (commit_fields T).2] at h4
    exact h4.symm
  have hbc : containsEvent history (beginEvent t) = true := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    exact (contains_event history (beginEvent t)).2 ⟨bt t, a, by omega, c⟩
  have hbi : chooseIndex history (beginEvent t) = bt t := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    obtain ⟨a2, b2, c2⟩ := choose_index history (beginEvent t) ⟨bt t, a, by omega, c⟩
    have h4 := cp_pos_begin (chooseIndex history (beginEvent t)) a2 (by omega) (by rw [c2]; exact (begin_fields t).1)
    rw [c2, (begin_fields t).2] at h4
    exact h4.symm
  have hconc : ∀ o, (¬containsEvent history (commitEvent o) = true ∨ (if containsEvent history (commitEvent o) = true then chooseIndex history (commitEvent o) else -1) > (if containsEvent history (beginEvent t) = true then chooseIndex history (beginEvent t) else -1)) ↔ (ct o = 0 ∨ bt t < ct o) := by
    intro o
    rw [if_pos hbc, hbi]
    by_cases h : ct o = 0
    · have hn : ¬ containsEvent history (commitEvent o) = true := fun hc => (hct o).1 hc h
      simp [hn, h]
    · have hc := (hct o).2 h
      rw [if_pos hc, hci o h]
      constructor
      · intro hh
        rcases hh with hh | hh
        · exact absurd hc hh
        · right; omega
      · intro hh
        rcases hh with hh | hh
        · exact absurd hh h
        · right; omega
  rw [hguard3]
  exact exists_congr fun o => and_congr (and_congr_right fun _ => and_congr_right fun _ => hconc o) (or_congr_left (hct o))

#chain_prove "FinishBlockedWrite/1/guard.3" by
  chain_prepare
  have hbtt : bt t ≠ 0 := (cp_wait_active t hguard0).1
  have hct : ∀ T, containsEvent history (commitEvent T) = true ↔ ct T ≠ 0 := by
    intro T
    constructor
    · intro h
      obtain ⟨i, h1, h2, h3⟩ := (contains_event history (commitEvent T)).1 h
      have h4 := cp_pos_commit i h1 (by omega) (by rw [h3]; exact (commit_fields T).1)
      rw [h3, (commit_fields T).2] at h4
      omega
    · intro h
      obtain ⟨a, b, c⟩ := cp_commit T h
      exact (contains_event history (commitEvent T)).2 ⟨ct T, a, by omega, c⟩
  have hci : ∀ T, ct T ≠ 0 → chooseIndex history (commitEvent T) = ct T := by
    intro T h
    obtain ⟨a, b, c⟩ := cp_commit T h
    obtain ⟨a2, b2, c2⟩ := choose_index history (commitEvent T) ⟨ct T, a, by omega, c⟩
    have h4 := cp_pos_commit (chooseIndex history (commitEvent T)) a2 (by omega) (by rw [c2]; exact (commit_fields T).1)
    rw [c2, (commit_fields T).2] at h4
    exact h4.symm
  have hbc : containsEvent history (beginEvent t) = true := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    exact (contains_event history (beginEvent t)).2 ⟨bt t, a, by omega, c⟩
  have hbi : chooseIndex history (beginEvent t) = bt t := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    obtain ⟨a2, b2, c2⟩ := choose_index history (beginEvent t) ⟨bt t, a, by omega, c⟩
    have h4 := cp_pos_begin (chooseIndex history (beginEvent t)) a2 (by omega) (by rw [c2]; exact (begin_fields t).1)
    rw [c2, (begin_fields t).2] at h4
    exact h4.symm
  have hconc : ∀ o, (¬containsEvent history (commitEvent o) = true ∨ (if containsEvent history (commitEvent o) = true then chooseIndex history (commitEvent o) else -1) > (if containsEvent history (beginEvent t) = true then chooseIndex history (beginEvent t) else -1)) ↔ (ct o = 0 ∨ bt t < ct o) := by
    intro o
    rw [if_pos hbc, hbi]
    by_cases h : ct o = 0
    · have hn : ¬ containsEvent history (commitEvent o) = true := fun hc => (hct o).1 hc h
      simp [hn, h]
    · have hc := (hct o).2 h
      rw [if_pos hc, hci o h]
      constructor
      · intro hh
        rcases hh with hh | hh
        · exact absurd hc hh
        · right; omega
      · intro hh
        rcases hh with hh | hh
        · exact absurd hh h
        · right; omega
  rw [hguard3]
  exact exists_congr fun o => and_congr (and_congr_right fun _ => and_congr_right fun _ => hconc o) (or_congr_left (hct o))

#chain_prove "FinishBlockedWrite/1/field.outConflict" by
  chain_prepare
  have hbtt : bt t ≠ 0 := (cp_wait_active t hguard0).1
  have hct : ∀ T, containsEvent history (commitEvent T) = true ↔ ct T ≠ 0 := by
    intro T
    constructor
    · intro h
      obtain ⟨i, h1, h2, h3⟩ := (contains_event history (commitEvent T)).1 h
      have h4 := cp_pos_commit i h1 (by omega) (by rw [h3]; exact (commit_fields T).1)
      rw [h3, (commit_fields T).2] at h4
      omega
    · intro h
      obtain ⟨a, b, c⟩ := cp_commit T h
      exact (contains_event history (commitEvent T)).2 ⟨ct T, a, by omega, c⟩
  have hci : ∀ T, ct T ≠ 0 → chooseIndex history (commitEvent T) = ct T := by
    intro T h
    obtain ⟨a, b, c⟩ := cp_commit T h
    obtain ⟨a2, b2, c2⟩ := choose_index history (commitEvent T) ⟨ct T, a, by omega, c⟩
    have h4 := cp_pos_commit (chooseIndex history (commitEvent T)) a2 (by omega) (by rw [c2]; exact (commit_fields T).1)
    rw [c2, (commit_fields T).2] at h4
    exact h4.symm
  have hbc : containsEvent history (beginEvent t) = true := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    exact (contains_event history (beginEvent t)).2 ⟨bt t, a, by omega, c⟩
  have hbi : chooseIndex history (beginEvent t) = bt t := by
    obtain ⟨a, b, c⟩ := cp_begin t hbtt
    obtain ⟨a2, b2, c2⟩ := choose_index history (beginEvent t) ⟨bt t, a, by omega, c⟩
    have h4 := cp_pos_begin (chooseIndex history (beginEvent t)) a2 (by omega) (by rw [c2]; exact (begin_fields t).1)
    rw [c2, (begin_fields t).2] at h4
    exact h4.symm
  have hconc : ∀ o, (¬containsEvent history (commitEvent o) = true ∨ (if containsEvent history (commitEvent o) = true then chooseIndex history (commitEvent o) else -1) > (if containsEvent history (beginEvent t) = true then chooseIndex history (beginEvent t) else -1)) ↔ (ct o = 0 ∨ bt t < ct o) := by
    intro o
    rw [if_pos hbc, hbi]
    by_cases h : ct o = 0
    · have hn : ¬ containsEvent history (commitEvent o) = true := fun hc => (hct o).1 hc h
      simp [hn, h]
    · have hc := (hct o).2 h
      rw [if_pos hc, hci o h]
      constructor
      · intro hh
        rcases hh with hh | hh
        · exact absurd hc hh
        · right; omega
      · intro hh
        rcases hh with hh | hh
        · exact absurd hh h
        · right; omega
  simp only [hconc x_2]

#chain_prove "Read/2/guard.6" by
  chain_prepare keep [seq_length_nonneg, subseq_length, subseq_entry_total, history_rank_zero]
  have hwx : wt x k ≠ 0 := by
    have hv5 : locksHold locks t k = true ∧ x = t ∨ ¬locksHold locks t k = true ∧ wt x k ≠ 0 ∧ ct x ≠ 0 ∧ ct x < bt t := by
      obtain ⟨i0, hi0a, hi0b, hi0c⟩ := (active_or_finalized history t).1 hguard0
      have hbt : bt t ≠ 0 := by
        have := cp_pos_began i0 hi0a (by omega)
        rwa [hi0c] at this
      obtain ⟨hb1, hb2, hb3⟩ := cp_begin t hbt
      obtain ⟨hc1, hc2, hc3⟩ := choose_index history (beginEvent t) ⟨bt t, hb1, by omega, hb3⟩
      have hst : chooseIndex history (beginEvent t) = bt t := by
        have h1 := cp_pos_begin _ hc1 (by omega) (by rw [hc3]; exact (begin_fields t).1)
        rw [hc3, (begin_fields t).2] at h1
        exact h1.symm
      rcases hguard4 with ⟨hl, hx⟩ | ⟨hl, hlen, hx⟩
      · exact Or.inl ⟨hl, hx⟩
      · right
        refine ⟨hl, ?_⟩
        rw [hst] at hlen hx
        obtain ⟨before, hbefore⟩ : ∃ b, b = TLA.TSeq.subSeq history 1 (bt t) := ⟨_, rfl⟩
        rw [← hbefore] at hlen hx
        have hlb : TLA.TSeq.len before = bt t := by
          have := subseq_length history 1 (bt t)
          rw [if_neg (by omega)] at this
          rw [hbefore]; omega
        have hnb : ∀ j, 1 ≤ j → j ≤ bt t → TLA.TSeq.nth before j = TLA.TSeq.nth history j := by
          intro j h1 h2
          rw [hbefore, subseq_entry_total history 1 (bt t) j h1 (by omega)]
          rw [show 1 + j - 1 = j by omega]
        obtain ⟨i, hi1, hi2, hik, hri⟩ := rk_surj (historyRank before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) _ (TLA.TSeq.len before) (seq_length_nonneg before) (history_rank_zero before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (history_rank_keep before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (history_rank_skip before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (TLA.TSeq.len (selectHistory before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k)) hlen (by rw [history_select_length])
        rcases hik with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hkind, hkey, hcont⟩
        · exact absurd h.symm enum_ne_1
        · exact absurd h.symm enum_ne_2
        have he := history_select_entry before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k i hi1 hi2 (Or.inr (Or.inr ⟨rfl, hkind, hkey, hcont⟩))
        have hi2' : i ≤ bt t := by omega
        rw [hri, hnb i hi1 hi2'] at he
        rw [he] at hx
        rw [hnb i hi1 hi2', hx] at hcont
        rw [hnb i hi1 hi2'] at hkind hkey
        obtain ⟨j, hj1, hj2, hj3⟩ := (contains_event before (commitEvent x)).1 hcont
        have hj2' : j ≤ bt t := by omega
        rw [hnb j hj1 hj2'] at hj3
        have hw := cp_pos_write i hi1 (by omega) hkind
        rw [hx, hkey] at hw
        have hc := cp_pos_commit j hj1 (by omega) (by rw [hj3]; exact (commit_fields x).1)
        rw [hj3, (commit_fields x).2] at hc
        have hne : j ≠ bt t := by
          intro h
          rw [h, hb3] at hj3
          have := congrArg eventKind hj3
          rw [(begin_fields t).1, (commit_fields x).1] at this
          exact enum_ne_3 this
        refine ⟨by omega, by omega, by omega⟩
    rcases hv5 with ⟨hl, hxt⟩ | ⟨_, h, _⟩
    · rw [hxt]; exact cp_lock_written t k hl
    · exact h
  have hct : ∀ T, containsEvent history (commitEvent T) = true ↔ ct T ≠ 0 := by
    intro T
    constructor
    · intro h
      obtain ⟨i, h1, h2, h3⟩ := (contains_event history (commitEvent T)).1 h
      have h4 := cp_pos_commit i h1 (by omega) (by rw [h3]; exact (commit_fields T).1)
      rw [h3, (commit_fields T).2] at h4
      omega
    · intro h
      obtain ⟨a, b, c⟩ := cp_commit T h
      exact (contains_event history (commitEvent T)).2 ⟨ct T, a, by omega, c⟩
  obtain ⟨hw1, hw2, hw3⟩ := cp_write x k hwx
  have hbwk : ∀ y, wt y k ≠ 0 → (1 ≤ wt y k ∧ wt y k ≤ TLA.TSeq.len history ∧ TLA.TSeq.nth history (wt y k) = writeEvent y k) := by
    intro y hy
    obtain ⟨a, b, c⟩ := cp_write y k hy
    exact ⟨a, by omega, c⟩
  have hw2' : wt x k ≤ TLA.TSeq.len history := by omega
  have F0 := history_rank_zero history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F1 := history_rank_keep history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F2 := history_rank_skip history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F3 := history_select_entry history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F4 := history_select_length history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have hmono := rk_mono _ _ _ F1 F2
  have hstrict := rk_strict _ _ _ F1 F2
  have hnonneg := rk_nonneg _ _ _ F0 F1 F2
  have hsurj := rk_surj _ _ _ (seq_length_nonneg history) F0 F1 F2
  generalize hW : selectHistory history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k = W at F3 F4 hguard5
  generalize hR : historyRank history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k = rank at F0 F1 F2 F3 F4 hmono hstrict hnonneg hsurj
  have hkept : ∀ y, wt y k ≠ 0 → TLA.TSeq.nth W (rank (wt y k)) = writeEvent y k := by
    intro y hy
    obtain ⟨a, b, c⟩ := hbwk y hy
    have := F3 (wt y k) a b (Or.inr (Or.inl ⟨rfl, by rw [c]; exact (write_fields y k).1, by rw [c]; exact (write_fields y k).2.2⟩))
    rw [c] at this
    exact this
  have hr1 : 1 ≤ rank (wt x k) ∧ rank (wt x k) ≤ TLA.TSeq.len W := by
    have h1 := F1 (wt x k) hw1 hw2' (Or.inr (Or.inl ⟨rfl, by rw [hw3]; exact (write_fields x k).1, by rw [hw3]; exact (write_fields x k).2.2⟩))
    have h2 := hnonneg (wt x k - 1) (by omega) (by omega)
    have h3 := hmono (wt x k) (TLA.TSeq.len history) (by omega) hw2' le_rfl
    omega
  have hidx : chooseIndex W (writeEvent x k) = rank (wt x k) := by
    obtain ⟨c1, c2, c3⟩ := choose_index W (writeEvent x k) ⟨rank (wt x k), hr1.1, hr1.2, hkept x hwx⟩
    obtain ⟨j, hj1, hj2, hjk, hjr⟩ := hsurj (chooseIndex W (writeEvent x k)) c1 (by omega)
    have hthis := F3 j hj1 hj2 hjk
    rw [hjr, c3] at hthis
    rcases hjk with ⟨h, _⟩ | ⟨_, hkind, hkey⟩ | ⟨h, _⟩
    · exact absurd h.symm enum_ne_0
    · have hwj := cp_pos_write j hj1 (by omega) hkind
      rw [← hthis, (write_fields x k).2.1, (write_fields x k).2.2] at hwj
      rw [hwj]
      exact hjr.symm
    · exact absurd h enum_ne_2
  have L1 : ∀ y, TLA.TSeq.len W = TLA.TSeq.len W → (activeOrFinalized (TLA.TSeq.subSeq W (chooseIndex W (writeEvent x k) + 1) (TLA.TSeq.len W)) y = true ↔ (wt y k ≠ 0 ∧ wt x k < wt y k)) := by
    intro y _
    rw [hidx, active_or_finalized]
    have hlenN : TLA.TSeq.len (TLA.TSeq.subSeq W (rank (wt x k) + 1) (TLA.TSeq.len W)) = TLA.TSeq.len W - rank (wt x k) := by
      rw [subseq_length]
      split_ifs <;> omega
    constructor
    · rintro ⟨p, hp1, hp2, hp3⟩
      rw [subseq_entry_total W _ _ p hp1 (by omega)] at hp3
      obtain ⟨j, hj1, hj2, hjk, hjr⟩ := hsurj (rank (wt x k) + 1 + p - 1) (by omega) (by omega)
      have hthis := F3 j hj1 hj2 hjk
      rw [hjr] at hthis
      rw [hthis] at hp3
      rcases hjk with ⟨h, _⟩ | ⟨_, hkind, hkey⟩ | ⟨h, _⟩
      · exact absurd h.symm enum_ne_0
      · have hev := (event_rebuild (TLA.TSeq.nth history j)).2.2.2.2 hkind
        have hwj := cp_pos_write j hj1 (by omega) hkind
        rw [hp3, hkey] at hwj
        refine ⟨by omega, ?_⟩
        by_contra hlt
        have := hmono j (wt x k) (by omega) (by omega) hw2'
        omega
      · exact absurd h enum_ne_2
    · rintro ⟨hy, hlt⟩
      obtain ⟨b1, b2, b3⟩ := hbwk y hy
      have hs1 := hstrict (wt x k) (wt y k) (by omega) hlt b2 (Or.inr (Or.inl ⟨rfl, by rw [b3]; exact (write_fields y k).1, by rw [b3]; exact (write_fields y k).2.2⟩))
      have hm1 := hmono (wt y k) (TLA.TSeq.len history) (by omega) b2 le_rfl
      refine ⟨rank (wt y k) - rank (wt x k), by omega, by omega, ?_⟩
      rw [subseq_entry_total W _ _ _ (by omega) (by omega)]
      rw [show rank (wt x k) + 1 + (rank (wt y k) - rank (wt x k)) - 1 = rank (wt y k) by omega, hkept y hy, (write_fields y k).2.1]
  rw [hguard5]
  exact exists_congr fun y => and_congr (L1 y rfl) (and_congr (hct y) Iff.rfl)

#chain_prove "Read/2/guard.7" by
  chain_prepare keep [seq_length_nonneg, subseq_length, subseq_entry_total, history_rank_zero]
  have hwx : wt x k ≠ 0 := by
    have hv5 : locksHold locks t k = true ∧ x = t ∨ ¬locksHold locks t k = true ∧ wt x k ≠ 0 ∧ ct x ≠ 0 ∧ ct x < bt t := by
      obtain ⟨i0, hi0a, hi0b, hi0c⟩ := (active_or_finalized history t).1 hguard0
      have hbt : bt t ≠ 0 := by
        have := cp_pos_began i0 hi0a (by omega)
        rwa [hi0c] at this
      obtain ⟨hb1, hb2, hb3⟩ := cp_begin t hbt
      obtain ⟨hc1, hc2, hc3⟩ := choose_index history (beginEvent t) ⟨bt t, hb1, by omega, hb3⟩
      have hst : chooseIndex history (beginEvent t) = bt t := by
        have h1 := cp_pos_begin _ hc1 (by omega) (by rw [hc3]; exact (begin_fields t).1)
        rw [hc3, (begin_fields t).2] at h1
        exact h1.symm
      rcases hguard4 with ⟨hl, hx⟩ | ⟨hl, hlen, hx⟩
      · exact Or.inl ⟨hl, hx⟩
      · right
        refine ⟨hl, ?_⟩
        rw [hst] at hlen hx
        obtain ⟨before, hbefore⟩ : ∃ b, b = TLA.TSeq.subSeq history 1 (bt t) := ⟨_, rfl⟩
        rw [← hbefore] at hlen hx
        have hlb : TLA.TSeq.len before = bt t := by
          have := subseq_length history 1 (bt t)
          rw [if_neg (by omega)] at this
          rw [hbefore]; omega
        have hnb : ∀ j, 1 ≤ j → j ≤ bt t → TLA.TSeq.nth before j = TLA.TSeq.nth history j := by
          intro j h1 h2
          rw [hbefore, subseq_entry_total history 1 (bt t) j h1 (by omega)]
          rw [show 1 + j - 1 = j by omega]
        obtain ⟨i, hi1, hi2, hik, hri⟩ := rk_surj (historyRank before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) _ (TLA.TSeq.len before) (seq_length_nonneg before) (history_rank_zero before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (history_rank_keep before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (history_rank_skip before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (TLA.TSeq.len (selectHistory before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k)) hlen (by rw [history_select_length])
        rcases hik with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hkind, hkey, hcont⟩
        · exact absurd h.symm enum_ne_1
        · exact absurd h.symm enum_ne_2
        have he := history_select_entry before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k i hi1 hi2 (Or.inr (Or.inr ⟨rfl, hkind, hkey, hcont⟩))
        have hi2' : i ≤ bt t := by omega
        rw [hri, hnb i hi1 hi2'] at he
        rw [he] at hx
        rw [hnb i hi1 hi2', hx] at hcont
        rw [hnb i hi1 hi2'] at hkind hkey
        obtain ⟨j, hj1, hj2, hj3⟩ := (contains_event before (commitEvent x)).1 hcont
        have hj2' : j ≤ bt t := by omega
        rw [hnb j hj1 hj2'] at hj3
        have hw := cp_pos_write i hi1 (by omega) hkind
        rw [hx, hkey] at hw
        have hc := cp_pos_commit j hj1 (by omega) (by rw [hj3]; exact (commit_fields x).1)
        rw [hj3, (commit_fields x).2] at hc
        have hne : j ≠ bt t := by
          intro h
          rw [h, hb3] at hj3
          have := congrArg eventKind hj3
          rw [(begin_fields t).1, (commit_fields x).1] at this
          exact enum_ne_3 this
        refine ⟨by omega, by omega, by omega⟩
    rcases hv5 with ⟨hl, hxt⟩ | ⟨_, h, _⟩
    · rw [hxt]; exact cp_lock_written t k hl
    · exact h
  obtain ⟨hw1, hw2, hw3⟩ := cp_write x k hwx
  have hbwk : ∀ y, wt y k ≠ 0 → (1 ≤ wt y k ∧ wt y k ≤ TLA.TSeq.len history ∧ TLA.TSeq.nth history (wt y k) = writeEvent y k) := by
    intro y hy
    obtain ⟨a, b, c⟩ := cp_write y k hy
    exact ⟨a, by omega, c⟩
  have hw2' : wt x k ≤ TLA.TSeq.len history := by omega
  have F0 := history_rank_zero history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F1 := history_rank_keep history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F2 := history_rank_skip history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F3 := history_select_entry history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F4 := history_select_length history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have hmono := rk_mono _ _ _ F1 F2
  have hstrict := rk_strict _ _ _ F1 F2
  have hnonneg := rk_nonneg _ _ _ F0 F1 F2
  have hsurj := rk_surj _ _ _ (seq_length_nonneg history) F0 F1 F2
  generalize hW : selectHistory history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k = W at F3 F4 hguard6
  generalize hR : historyRank history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k = rank at F0 F1 F2 F3 F4 hmono hstrict hnonneg hsurj
  have hkept : ∀ y, wt y k ≠ 0 → TLA.TSeq.nth W (rank (wt y k)) = writeEvent y k := by
    intro y hy
    obtain ⟨a, b, c⟩ := hbwk y hy
    have := F3 (wt y k) a b (Or.inr (Or.inl ⟨rfl, by rw [c]; exact (write_fields y k).1, by rw [c]; exact (write_fields y k).2.2⟩))
    rw [c] at this
    exact this
  have hr1 : 1 ≤ rank (wt x k) ∧ rank (wt x k) ≤ TLA.TSeq.len W := by
    have h1 := F1 (wt x k) hw1 hw2' (Or.inr (Or.inl ⟨rfl, by rw [hw3]; exact (write_fields x k).1, by rw [hw3]; exact (write_fields x k).2.2⟩))
    have h2 := hnonneg (wt x k - 1) (by omega) (by omega)
    have h3 := hmono (wt x k) (TLA.TSeq.len history) (by omega) hw2' le_rfl
    omega
  have hidx : chooseIndex W (writeEvent x k) = rank (wt x k) := by
    obtain ⟨c1, c2, c3⟩ := choose_index W (writeEvent x k) ⟨rank (wt x k), hr1.1, hr1.2, hkept x hwx⟩
    obtain ⟨j, hj1, hj2, hjk, hjr⟩ := hsurj (chooseIndex W (writeEvent x k)) c1 (by omega)
    have hthis := F3 j hj1 hj2 hjk
    rw [hjr, c3] at hthis
    rcases hjk with ⟨h, _⟩ | ⟨_, hkind, hkey⟩ | ⟨h, _⟩
    · exact absurd h.symm enum_ne_0
    · have hwj := cp_pos_write j hj1 (by omega) hkind
      rw [← hthis, (write_fields x k).2.1, (write_fields x k).2.2] at hwj
      rw [hwj]
      exact hjr.symm
    · exact absurd h enum_ne_2
  have L1 : ∀ y, TLA.TSeq.len W = TLA.TSeq.len W → (activeOrFinalized (TLA.TSeq.subSeq W (chooseIndex W (writeEvent x k) + 1) (TLA.TSeq.len W)) y = true ↔ (wt y k ≠ 0 ∧ wt x k < wt y k)) := by
    intro y _
    rw [hidx, active_or_finalized]
    have hlenN : TLA.TSeq.len (TLA.TSeq.subSeq W (rank (wt x k) + 1) (TLA.TSeq.len W)) = TLA.TSeq.len W - rank (wt x k) := by
      rw [subseq_length]
      split_ifs <;> omega
    constructor
    · rintro ⟨p, hp1, hp2, hp3⟩
      rw [subseq_entry_total W _ _ p hp1 (by omega)] at hp3
      obtain ⟨j, hj1, hj2, hjk, hjr⟩ := hsurj (rank (wt x k) + 1 + p - 1) (by omega) (by omega)
      have hthis := F3 j hj1 hj2 hjk
      rw [hjr] at hthis
      rw [hthis] at hp3
      rcases hjk with ⟨h, _⟩ | ⟨_, hkind, hkey⟩ | ⟨h, _⟩
      · exact absurd h.symm enum_ne_0
      · have hev := (event_rebuild (TLA.TSeq.nth history j)).2.2.2.2 hkind
        have hwj := cp_pos_write j hj1 (by omega) hkind
        rw [hp3, hkey] at hwj
        refine ⟨by omega, ?_⟩
        by_contra hlt
        have := hmono j (wt x k) (by omega) (by omega) hw2'
        omega
      · exact absurd h enum_ne_2
    · rintro ⟨hy, hlt⟩
      obtain ⟨b1, b2, b3⟩ := hbwk y hy
      have hs1 := hstrict (wt x k) (wt y k) (by omega) hlt b2 (Or.inr (Or.inl ⟨rfl, by rw [b3]; exact (write_fields y k).1, by rw [b3]; exact (write_fields y k).2.2⟩))
      have hm1 := hmono (wt y k) (TLA.TSeq.len history) (by omega) b2 le_rfl
      refine ⟨rank (wt y k) - rank (wt x k), by omega, by omega, ?_⟩
      rw [subseq_entry_total W _ _ _ (by omega) (by omega)]
      rw [show rank (wt x k) + 1 + (rank (wt y k) - rank (wt x k)) - 1 = rank (wt y k) by omega, hkept y hy, (write_fields y k).2.1]
  rw [hguard6]
  exact or_congr (exists_congr fun y => L1 y rfl) Iff.rfl

#chain_prove "Read/2/field.inConflict" by
  chain_prepare keep [seq_length_nonneg, subseq_length, subseq_entry_total, history_rank_zero]
  have hwx : wt x k ≠ 0 := by
    have hv5 : locksHold locks t k = true ∧ x = t ∨ ¬locksHold locks t k = true ∧ wt x k ≠ 0 ∧ ct x ≠ 0 ∧ ct x < bt t := by
      obtain ⟨i0, hi0a, hi0b, hi0c⟩ := (active_or_finalized history t).1 hguard0
      have hbt : bt t ≠ 0 := by
        have := cp_pos_began i0 hi0a (by omega)
        rwa [hi0c] at this
      obtain ⟨hb1, hb2, hb3⟩ := cp_begin t hbt
      obtain ⟨hc1, hc2, hc3⟩ := choose_index history (beginEvent t) ⟨bt t, hb1, by omega, hb3⟩
      have hst : chooseIndex history (beginEvent t) = bt t := by
        have h1 := cp_pos_begin _ hc1 (by omega) (by rw [hc3]; exact (begin_fields t).1)
        rw [hc3, (begin_fields t).2] at h1
        exact h1.symm
      rcases hguard4 with ⟨hl, hx⟩ | ⟨hl, hlen, hx⟩
      · exact Or.inl ⟨hl, hx⟩
      · right
        refine ⟨hl, ?_⟩
        rw [hst] at hlen hx
        obtain ⟨before, hbefore⟩ : ∃ b, b = TLA.TSeq.subSeq history 1 (bt t) := ⟨_, rfl⟩
        rw [← hbefore] at hlen hx
        have hlb : TLA.TSeq.len before = bt t := by
          have := subseq_length history 1 (bt t)
          rw [if_neg (by omega)] at this
          rw [hbefore]; omega
        have hnb : ∀ j, 1 ≤ j → j ≤ bt t → TLA.TSeq.nth before j = TLA.TSeq.nth history j := by
          intro j h1 h2
          rw [hbefore, subseq_entry_total history 1 (bt t) j h1 (by omega)]
          rw [show 1 + j - 1 = j by omega]
        obtain ⟨i, hi1, hi2, hik, hri⟩ := rk_surj (historyRank before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) _ (TLA.TSeq.len before) (seq_length_nonneg before) (history_rank_zero before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (history_rank_keep before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (history_rank_skip before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k) (TLA.TSeq.len (selectHistory before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k)) hlen (by rw [history_select_length])
        rcases hik with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hkind, hkey, hcont⟩
        · exact absurd h.symm enum_ne_1
        · exact absurd h.symm enum_ne_2
        have he := history_select_entry before CahillSSI_v3.HistoryFilter_EnumClass.byCommittedWrite k i hi1 hi2 (Or.inr (Or.inr ⟨rfl, hkind, hkey, hcont⟩))
        have hi2' : i ≤ bt t := by omega
        rw [hri, hnb i hi1 hi2'] at he
        rw [he] at hx
        rw [hnb i hi1 hi2', hx] at hcont
        rw [hnb i hi1 hi2'] at hkind hkey
        obtain ⟨j, hj1, hj2, hj3⟩ := (contains_event before (commitEvent x)).1 hcont
        have hj2' : j ≤ bt t := by omega
        rw [hnb j hj1 hj2'] at hj3
        have hw := cp_pos_write i hi1 (by omega) hkind
        rw [hx, hkey] at hw
        have hc := cp_pos_commit j hj1 (by omega) (by rw [hj3]; exact (commit_fields x).1)
        rw [hj3, (commit_fields x).2] at hc
        have hne : j ≠ bt t := by
          intro h
          rw [h, hb3] at hj3
          have := congrArg eventKind hj3
          rw [(begin_fields t).1, (commit_fields x).1] at this
          exact enum_ne_3 this
        refine ⟨by omega, by omega, by omega⟩
    rcases hv5 with ⟨hl, hxt⟩ | ⟨_, h, _⟩
    · rw [hxt]; exact cp_lock_written t k hl
    · exact h
  obtain ⟨hw1, hw2, hw3⟩ := cp_write x k hwx
  have hbwk : ∀ y, wt y k ≠ 0 → (1 ≤ wt y k ∧ wt y k ≤ TLA.TSeq.len history ∧ TLA.TSeq.nth history (wt y k) = writeEvent y k) := by
    intro y hy
    obtain ⟨a, b, c⟩ := cp_write y k hy
    exact ⟨a, by omega, c⟩
  have hw2' : wt x k ≤ TLA.TSeq.len history := by omega
  have F0 := history_rank_zero history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F1 := history_rank_keep history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F2 := history_rank_skip history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F3 := history_select_entry history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have F4 := history_select_length history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k
  have hmono := rk_mono _ _ _ F1 F2
  have hstrict := rk_strict _ _ _ F1 F2
  have hnonneg := rk_nonneg _ _ _ F0 F1 F2
  have hsurj := rk_surj _ _ _ (seq_length_nonneg history) F0 F1 F2
  generalize hW : selectHistory history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k = W at F3 F4 ⊢
  generalize hR : historyRank history CahillSSI_v3.HistoryFilter_EnumClass.byWrite k = rank at F0 F1 F2 F3 F4 hmono hstrict hnonneg hsurj
  have hkept : ∀ y, wt y k ≠ 0 → TLA.TSeq.nth W (rank (wt y k)) = writeEvent y k := by
    intro y hy
    obtain ⟨a, b, c⟩ := hbwk y hy
    have := F3 (wt y k) a b (Or.inr (Or.inl ⟨rfl, by rw [c]; exact (write_fields y k).1, by rw [c]; exact (write_fields y k).2.2⟩))
    rw [c] at this
    exact this
  have hr1 : 1 ≤ rank (wt x k) ∧ rank (wt x k) ≤ TLA.TSeq.len W := by
    have h1 := F1 (wt x k) hw1 hw2' (Or.inr (Or.inl ⟨rfl, by rw [hw3]; exact (write_fields x k).1, by rw [hw3]; exact (write_fields x k).2.2⟩))
    have h2 := hnonneg (wt x k - 1) (by omega) (by omega)
    have h3 := hmono (wt x k) (TLA.TSeq.len history) (by omega) hw2' le_rfl
    omega
  have hidx : chooseIndex W (writeEvent x k) = rank (wt x k) := by
    obtain ⟨c1, c2, c3⟩ := choose_index W (writeEvent x k) ⟨rank (wt x k), hr1.1, hr1.2, hkept x hwx⟩
    obtain ⟨j, hj1, hj2, hjk, hjr⟩ := hsurj (chooseIndex W (writeEvent x k)) c1 (by omega)
    have hthis := F3 j hj1 hj2 hjk
    rw [hjr, c3] at hthis
    rcases hjk with ⟨h, _⟩ | ⟨_, hkind, hkey⟩ | ⟨h, _⟩
    · exact absurd h.symm enum_ne_0
    · have hwj := cp_pos_write j hj1 (by omega) hkind
      rw [← hthis, (write_fields x k).2.1, (write_fields x k).2.2] at hwj
      rw [hwj]
      exact hjr.symm
    · exact absurd h enum_ne_2
  have L1 : ∀ y, TLA.TSeq.len W = TLA.TSeq.len W → (activeOrFinalized (TLA.TSeq.subSeq W (chooseIndex W (writeEvent x k) + 1) (TLA.TSeq.len W)) y = true ↔ (wt y k ≠ 0 ∧ wt x k < wt y k)) := by
    intro y _
    rw [hidx, active_or_finalized]
    have hlenN : TLA.TSeq.len (TLA.TSeq.subSeq W (rank (wt x k) + 1) (TLA.TSeq.len W)) = TLA.TSeq.len W - rank (wt x k) := by
      rw [subseq_length]
      split_ifs <;> omega
    constructor
    · rintro ⟨p, hp1, hp2, hp3⟩
      rw [subseq_entry_total W _ _ p hp1 (by omega)] at hp3
      obtain ⟨j, hj1, hj2, hjk, hjr⟩ := hsurj (rank (wt x k) + 1 + p - 1) (by omega) (by omega)
      have hthis := F3 j hj1 hj2 hjk
      rw [hjr] at hthis
      rw [hthis] at hp3
      rcases hjk with ⟨h, _⟩ | ⟨_, hkind, hkey⟩ | ⟨h, _⟩
      · exact absurd h.symm enum_ne_0
      · have hev := (event_rebuild (TLA.TSeq.nth history j)).2.2.2.2 hkind
        have hwj := cp_pos_write j hj1 (by omega) hkind
        rw [hp3, hkey] at hwj
        refine ⟨by omega, ?_⟩
        by_contra hlt
        have := hmono j (wt x k) (by omega) (by omega) hw2'
        omega
      · exact absurd h enum_ne_2
    · rintro ⟨hy, hlt⟩
      obtain ⟨b1, b2, b3⟩ := hbwk y hy
      have hs1 := hstrict (wt x k) (wt y k) (by omega) hlt b2 (Or.inr (Or.inl ⟨rfl, by rw [b3]; exact (write_fields y k).1, by rw [b3]; exact (write_fields y k).2.2⟩))
      have hm1 := hmono (wt y k) (TLA.TSeq.len history) (by omega) b2 le_rfl
      refine ⟨rank (wt y k) - rank (wt x k), by omega, by omega, ?_⟩
      rw [subseq_entry_total W _ _ _ (by omega) (by omega)]
      rw [show rank (wt x k) + 1 + (rank (wt y k) - rank (wt x k)) - 1 = rank (wt y k) by omega, hkept y hy, (write_fields y k).2.1]
  exact if_congr (or_congr (L1 _ rfl).symm Iff.rfl) rfl rfl
end Step_4
open Step_4

set_option chain.useDerivedTransitions true in
set_option chain.pruneCoupledBranches false in
set_option chain.relativeProofNames true in
#chain_step GuardsOverGhosts : CahillSSI_v3 => CahillSSI_v4
  preserve [CahillSerializable] from [CahillSerializable]
  kind modify_action
  state_map s => {
      history := s.history,
      locks := s.locks,
      waits := s.waits,
      inConflict := s.inConflict,
      outConflict := s.outConflict,
      holdingSIREADlocks := s.holdingSIREADlocks,
      clk := s.clk,
      bt := s.bt,
      ct := s.ct,
      abd := s.abd,
      rd := s.rd,
      wt := s.wt }
  theory_map th => {
      beginEvent := th.beginEvent,
      commitEvent := th.commitEvent,
      abortEvent := th.abortEvent,
      readEvent := th.readEvent,
      writeEvent := th.writeEvent,
      eventKind := th.eventKind,
      eventTxn := th.eventTxn,
      eventReason := th.eventReason,
      eventKey := th.eventKey,
      eventVersion := th.eventVersion,
      selectHistory := th.selectHistory,
      historyRank := th.historyRank,
      chooseIndex := th.chooseIndex,
      containsEvent := th.containsEvent,
      activeOrFinalized := th.activeOrFinalized,
      aborted := th.aborted,
      readKeys := th.readKeys,
      noTxnChoice := th.noTxnChoice,
      chooseTxn := th.chooseTxn,
      abortLosers := th.abortLosers,
      abortSeq := th.abortSeq,
      locksEmpty := th.locksEmpty,
      locksHold := th.locksHold,
      grantLock := th.grantLock,
      releaseLocks := th.releaseLocks,
      releaseCommitLocks := th.releaseCommitLocks,
      waitsEmpty := th.waitsEmpty,
      hasWait := th.hasWait,
      waitKey := th.waitKey,
      setWait := th.setWait,
      clearWait := th.clearWait,
      clearLoserWaits := th.clearLoserWaits,
      reachesInSerializationGraph := th.reachesInSerializationGraph }
  coupled_by [cp_clk, cp_begin, cp_commit, cp_write, cp_abort, cp_read, cp_pos_begin, cp_pos_commit, cp_pos_write, cp_pos_read, cp_pos_began, cp_wait_active, cp_written_locked, cp_lock_written, cp_begun_finite]
  action_map
    Begin t => Begin t
    Commit t => Commit t
    ChooseToAbort t => ChooseToAbort t
    Read t k => Read t k
    StartWriteMayBlock t k => StartWriteMayBlock t k
    FinishBlockedWrite t => FinishBlockedWrite t

end
