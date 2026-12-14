import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.ablation.«premise-selection».proofs.«openaddressing-premises-off».V2
import results.ablation.«premise-selection».proofs.«openaddressing-premises-off».V3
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

namespace Step_3

@[chain_leaf (by
  have hR : 0 ≤ cardReader := card_reader_nonneg
  have hW : waitCnt = cardWriter - 1 + cardReader := hguard1
  revert hR hW
  chain_prepare)]
theorem WaitIns.path0.«guard.1»
    (writer : Type)
    [inst : Inhabited writer]
    (intSeq : Type)
    [inst_1 : Inhabited intSeq]
    (pcT : Type)
    [inst_2 : Inhabited pcT]
    [fingerprints : TLA.TSeq ℤ intSeq]
    [pcT_Enum : OpenAddress_v2.pcT_EnumClass pcT]
    (w : writer)
    (cardWriter : ℤ)
    (cardReader : ℤ)
    (writerIdx : writer → ℤ)
    (card_writer_positive : cardWriter ≥ 1)
    (card_reader_nonneg : cardReader ≥ 0)
    (writer_idx_range : ∀ (w : writer), 0 ≤ writerIdx w ∧ writerIdx w < cardWriter)
    (writer_idx_injective : ∀ (w v : writer), writerIdx w = writerIdx v → w = v)
    (writer_idx_onto : ∀ (k : ℤ), 0 ≤ k → k < cardWriter → ∃ w, writerIdx w = k)
    (waitCnt : ℤ)
    (cntW : ℤ → ℤ)
    (pcOf : writer → pcT)
    (stackFull : writer → Bool)
    (hguard0 : pcOf w = OpenAddress_v2.pcT_EnumClass.PcWaitIns)
    (hguard1 : waitCnt = cardWriter - 1 + cardReader)
    (cnt_below_zero : ∀ N ≤ 0, cntW N = 0)
    (cnt_step : ∀ (V : writer), cntW (writerIdx V + 1) = cntW (writerIdx V) + if pcOf V = OpenAddress_v2.pcT_EnumClass.PcWaitEv ∨ pcOf V = OpenAddress_v2.pcT_EnumClass.PcEndWEv then 1 else 0)
    (cnt_above_top : ∀ (N : ℤ), cardWriter ≤ N → cntW N = cntW cardWriter)
    (cnt_is_waitcnt : waitCnt = cntW cardWriter)
    (stack_full_inside_evict : ∀ (W : writer), stackFull W = Bool.true ↔ pcOf W =
      OpenAddress_v2.pcT_EnumClass.PcStrIns ∨ pcOf W = OpenAddress_v2.pcT_EnumClass.PcNestedIns ∨ pcOf W =
      OpenAddress_v2.pcT_EnumClass.PcSet ∨ pcOf W = OpenAddress_v2.pcT_EnumClass.PcFlush ∨ pcOf W =
      OpenAddress_v2.pcT_EnumClass.PcRtrn)
    (enum_ne_0 : OpenAddress_v2.pcT_EnumClass.PcWaitEv ≠ OpenAddress_v2.pcT_EnumClass.PcEndWEv)
    (enum_ne_1 : OpenAddress_v2.pcT_EnumClass.PcWaitEv ≠ OpenAddress_v2.pcT_EnumClass.PcWaitIns)
    (enum_ne_2 : OpenAddress_v2.pcT_EnumClass.PcWaitEv ≠ OpenAddress_v2.pcT_EnumClass.PcStrIns)
    (enum_ne_3 : OpenAddress_v2.pcT_EnumClass.PcWaitEv ≠ OpenAddress_v2.pcT_EnumClass.PcNestedIns)
    (enum_ne_4 : OpenAddress_v2.pcT_EnumClass.PcWaitEv ≠ OpenAddress_v2.pcT_EnumClass.PcSet)
    (enum_ne_5 : OpenAddress_v2.pcT_EnumClass.PcWaitEv ≠ OpenAddress_v2.pcT_EnumClass.PcFlush)
    (enum_ne_6 : OpenAddress_v2.pcT_EnumClass.PcWaitEv ≠ OpenAddress_v2.pcT_EnumClass.PcRtrn)
    (enum_ne_7 : OpenAddress_v2.pcT_EnumClass.PcEndWEv ≠ OpenAddress_v2.pcT_EnumClass.PcWaitIns)
    (enum_ne_8 : OpenAddress_v2.pcT_EnumClass.PcEndWEv ≠ OpenAddress_v2.pcT_EnumClass.PcStrIns)
    (enum_ne_9 : OpenAddress_v2.pcT_EnumClass.PcEndWEv ≠ OpenAddress_v2.pcT_EnumClass.PcNestedIns)
    (enum_ne_10 : OpenAddress_v2.pcT_EnumClass.PcEndWEv ≠ OpenAddress_v2.pcT_EnumClass.PcSet)
    (enum_ne_11 : OpenAddress_v2.pcT_EnumClass.PcEndWEv ≠ OpenAddress_v2.pcT_EnumClass.PcFlush)
    (enum_ne_12 : OpenAddress_v2.pcT_EnumClass.PcEndWEv ≠ OpenAddress_v2.pcT_EnumClass.PcRtrn)
    (enum_ne_13 : OpenAddress_v2.pcT_EnumClass.PcWaitIns ≠ OpenAddress_v2.pcT_EnumClass.PcStrIns)
    (enum_ne_14 : OpenAddress_v2.pcT_EnumClass.PcWaitIns ≠ OpenAddress_v2.pcT_EnumClass.PcNestedIns)
    (enum_ne_15 : OpenAddress_v2.pcT_EnumClass.PcWaitIns ≠ OpenAddress_v2.pcT_EnumClass.PcSet)
    (enum_ne_16 : OpenAddress_v2.pcT_EnumClass.PcWaitIns ≠ OpenAddress_v2.pcT_EnumClass.PcFlush)
    (enum_ne_17 : OpenAddress_v2.pcT_EnumClass.PcWaitIns ≠ OpenAddress_v2.pcT_EnumClass.PcRtrn)
    (enum_ne_18 : OpenAddress_v2.pcT_EnumClass.PcStrIns ≠ OpenAddress_v2.pcT_EnumClass.PcNestedIns)
    (enum_ne_19 : OpenAddress_v2.pcT_EnumClass.PcStrIns ≠ OpenAddress_v2.pcT_EnumClass.PcSet)
    (enum_ne_20 : OpenAddress_v2.pcT_EnumClass.PcStrIns ≠ OpenAddress_v2.pcT_EnumClass.PcFlush)
    (enum_ne_21 : OpenAddress_v2.pcT_EnumClass.PcStrIns ≠ OpenAddress_v2.pcT_EnumClass.PcRtrn)
    (enum_ne_22 : OpenAddress_v2.pcT_EnumClass.PcNestedIns ≠ OpenAddress_v2.pcT_EnumClass.PcSet)
    (enum_ne_23 : OpenAddress_v2.pcT_EnumClass.PcNestedIns ≠ OpenAddress_v2.pcT_EnumClass.PcFlush)
    (enum_ne_24 : OpenAddress_v2.pcT_EnumClass.PcNestedIns ≠ OpenAddress_v2.pcT_EnumClass.PcRtrn)
    (enum_ne_25 : OpenAddress_v2.pcT_EnumClass.PcSet ≠ OpenAddress_v2.pcT_EnumClass.PcFlush)
    (enum_ne_26 : OpenAddress_v2.pcT_EnumClass.PcSet ≠ OpenAddress_v2.pcT_EnumClass.PcRtrn)
    (enum_ne_27 : OpenAddress_v2.pcT_EnumClass.PcFlush ≠ OpenAddress_v2.pcT_EnumClass.PcRtrn)
    (enum_cases_28 : pcOf w = OpenAddress_v2.pcT_EnumClass.PcPick ∨ pcOf w =
      OpenAddress_v2.pcT_EnumClass.PcPut ∨ pcOf w = OpenAddress_v2.pcT_EnumClass.PcWaitEv ∨ pcOf w =
      OpenAddress_v2.pcT_EnumClass.PcEndWEv ∨ pcOf w = OpenAddress_v2.pcT_EnumClass.PcChkSnc ∨ pcOf w =
      OpenAddress_v2.pcT_EnumClass.PcCntns ∨ pcOf w = OpenAddress_v2.pcT_EnumClass.PcOnSnc ∨ pcOf w =
      OpenAddress_v2.pcT_EnumClass.PcInsrt ∨ pcOf w = OpenAddress_v2.pcT_EnumClass.PcIsMth ∨ pcOf w =
      OpenAddress_v2.pcT_EnumClass.PcCas ∨ pcOf w = OpenAddress_v2.pcT_EnumClass.PcTryEv ∨ pcOf w =
      OpenAddress_v2.pcT_EnumClass.PcWaitIns ∨ pcOf w = OpenAddress_v2.pcT_EnumClass.PcEndEv ∨ pcOf w =
      OpenAddress_v2.pcT_EnumClass.PcDone ∨ pcOf w = OpenAddress_v2.pcT_EnumClass.PcStrIns ∨ pcOf w =
      OpenAddress_v2.pcT_EnumClass.PcNestedIns ∨ pcOf w = OpenAddress_v2.pcT_EnumClass.PcSet ∨ pcOf w =
      OpenAddress_v2.pcT_EnumClass.PcFlush ∨ pcOf w = OpenAddress_v2.pcT_EnumClass.PcRtrn) :
    0 ≤ cardReader → waitCnt = cardWriter - 1 + cardReader → ∀ (v : writer), ¬v = w → pcOf v =
      OpenAddress_v2.pcT_EnumClass.PcWaitEv ∨ pcOf v = OpenAddress_v2.pcT_EnumClass.PcEndWEv := by
  intro hR hW
  intro v hvw
  by_contra hn
  have hC : waitCnt = cntW cardWriter := by assumption
  have hw : pcOf w = (OpenAddress_v2.pcT_EnumClass.PcWaitIns : pcT) := by assumption
  have hrange : ∀ u : writer, 0 ≤ writerIdx u ∧ writerIdx u < cardWriter := by assumption
  have hinj : ∀ u u' : writer, writerIdx u = writerIdx u' → u = u' := by assumption
  have onto : ∀ k : ℤ, 0 ≤ k → k < cardWriter → ∃ u, writerIdx u = k := by assumption
  have cb : ∀ N : ℤ, N ≤ 0 → cntW N = 0 := by assumption
  have cs : ∀ V : writer, cntW (writerIdx V + 1) = cntW (writerIdx V) +
      ite (pcOf V = (OpenAddress_v2.pcT_EnumClass.PcWaitEv : pcT) ∨ pcOf V = (OpenAddress_v2.pcT_EnumClass.PcEndWEv : pcT)) 1 0 := by assumption
  have step : ∀ k : ℤ, 0 ≤ k → k < cardWriter → k - cntW k ≤ (k+1) - cntW (k+1) := by
    intro k hk0 hk1
    obtain ⟨V, hV⟩ := onto k hk0 hk1
    have hcs := cs V
    rw [hV] at hcs
    by_cases hp : (pcOf V = (OpenAddress_v2.pcT_EnumClass.PcWaitEv : pcT) ∨ pcOf V = (OpenAddress_v2.pcT_EnumClass.PcEndWEv : pcT))
    · rw [if_pos hp] at hcs
      omega
    · rw [if_neg hp] at hcs
      omega
  have mono : ∀ n : ℕ, ∀ a : ℤ, 0 ≤ a → a ≤ (n:ℤ) → (n:ℤ) ≤ cardWriter → a - cntW a ≤ (n:ℤ) - cntW (n:ℤ) := by
    intro n
    induction n
    · intro a h0 h1 h2
      have ha : a = 0 := by omega
      subst ha
      simp
    · rename_i n ih
      intro a h0 h1 h2
      push_cast at h1 h2 ⊢
      by_cases hle : a ≤ (n:ℤ)
      · have h3 := ih a h0 hle (by omega)
        have h4 := step (n:ℤ) (by omega) (by omega)
        omega
      · have ha : a = (n:ℤ)+1 := by omega
        subst ha
        omega
  have mono' : ∀ a b : ℤ, 0 ≤ a → a ≤ b → b ≤ cardWriter → a - cntW a ≤ b - cntW b := by
    intro a b h0 h1 h2
    have hm := mono b.toNat a h0 (by omega) (by omega)
    rwa [Int.toNat_of_nonneg (by omega)] at hm
  have incr : ∀ V : writer, ¬ (pcOf V = (OpenAddress_v2.pcT_EnumClass.PcWaitEv : pcT) ∨ pcOf V = (OpenAddress_v2.pcT_EnumClass.PcEndWEv : pcT)) → cntW (writerIdx V + 1) = cntW (writerIdx V) := by
    intro V hV
    have hcs := cs V
    rw [if_neg hV] at hcs
    omega
  have hwn : ¬ (pcOf w = (OpenAddress_v2.pcT_EnumClass.PcWaitEv : pcT) ∨ pcOf w = (OpenAddress_v2.pcT_EnumClass.PcEndWEv : pcT)) := by
    intro h
    rcases h with h | h
    · exact enum_ne_1 (h.symm.trans hw)
    · exact enum_ne_7 (h.symm.trans hw)
  have iv := incr v hn
  have iw := incr w hwn
  have hne : writerIdx v ≠ writerIdx w := fun h => hvw (hinj _ _ h)
  have rv := hrange v
  have rww := hrange w
  have c0 := cb 0 le_rfl
  rcases lt_or_gt_of_ne hne with h | h
  · have m1 := mono' 0 (writerIdx v) le_rfl rv.1 (by omega)
    have m2 := mono' (writerIdx v + 1) (writerIdx w) (by omega) (by omega) (by omega)
    have m3 := mono' (writerIdx w + 1) cardWriter (by omega) (by omega) le_rfl
    omega
  · have m1 := mono' 0 (writerIdx w) le_rfl rww.1 (by omega)
    have m2 := mono' (writerIdx w + 1) (writerIdx v) (by omega) (by omega) (by omega)
    have m3 := mono' (writerIdx v + 1) cardWriter (by omega) (by omega) le_rfl
    omega
end Step_3
open Step_3

set_option chain.relativeProofNames true in
#chain_step WaitInsExclusive : OpenAddress_v2 => OpenAddress_v3
  preserve [CompleteAsSafety, Consistent, Contains, Duplicates, Sorted] from [CompleteAsSafety, Consistent, Contains, Duplicates, Sorted]
  kind modify_action
  state_map s => {
      tableVal := s.tableVal,
      tableEmpty := s.tableEmpty,
      external := s.external,
      newexternal := s.newexternal,
      evict := s.evict,
      waitCnt := s.waitCnt,
      cntW := s.cntW,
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
      hm := th.hm,
      probe := th.probe,
      md := th.md,
      wrp := th.wrp,
      ab := th.ab,
      mn := th.mn,
      monoHomes := th.monoHomes }
  coupled_by [cnt_below_zero, cnt_step, cnt_above_top, cnt_is_waitcnt, stack_full_inside_evict]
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
