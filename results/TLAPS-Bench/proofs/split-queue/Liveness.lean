import VeilChain
import ShrinkVCPremises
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

veil module IvySplitQueue

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
type index
immutable function indexValue : index → Int
immutable individual zeroIndex : index

relation begun : index → Bool
relation done : index → Bool
relation queue : index → Bool
individual firstq : index

#gen_state

assumption [indexNonnegative] ∀ i, 0 ≤ indexValue i
assumption [indexInjective] ∀ i j, indexValue i = indexValue j → i = j
assumption [indexZero] indexValue zeroIndex = 0
assumption [indexRange] ∀ n : Int, 0 ≤ n → ∃ i, indexValue i = n

ghost relation pending (i : index) := begun i ∧ ¬ done i

ghost relation firstUndone (i : index) :=
  pending i ∧ ∀ j, pending j → indexValue i ≤ indexValue j

after_init {
  begun I := false
  done I := false
  let q : (index → Bool) :| True
  queue I := q I
  firstq := zeroIndex
}

action Send (lt : index) (kind : Bool) {
  require ∀ i, begun i → indexValue i < indexValue lt
  begun lt := true
  queue lt := kind
  if ∃ i : index, pending i then
    let first : index :| firstUndone first
    firstq := first
}

action Recv1 {
  let x : index :| firstUndone x ∧ queue x
  done x := true
  if ∃ i : index, pending i then
    let first : index :| firstUndone first
    firstq := first
}

action Recv2 {
  let x : index :| firstUndone x ∧ ¬ queue x
  done x := true
  if ∃ i : index, pending i then
    let first : index :| firstUndone first
    firstq := first
}

action stutter {
  pure ()
}

temporal [WorkCompletion]
  (𝒲ℱ Recv1 ∧ 𝒲ℱ Recv2) →
    ∀ i : index, (⌜ begun i ⌝ ↝ ⌜ done i ⌝)

-- lemma module MinIndex
section
/-- A nonempty set of indices has a least element by `f`, when `f` is nonnegative. -/
theorem exists_min_by_nonneg {α : Type} (f : α → Int) (hnn : ∀ a, 0 ≤ f a)
    (P : α → Prop) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  have hwf : WellFounded (fun a b : α => (f a).toNat < (f b).toNat) :=
    InvImage.wf (fun a => (f a).toNat) Nat.lt_wfRel.wf
  obtain ⟨a, ha, hmin⟩ := hwf.has_min {x | P x} h
  refine ⟨a, ha, fun b hb => ?_⟩
  have hb' := hmin b hb
  have h1 := hnn a
  have h2 := hnn b
  omega
end

-- Representation: `firstq` names the least pending index whenever some index
-- is pending. Every action that changes `begun`/`done` reassigns `firstq` to a
-- `firstUndone` pick when a pending index remains, so each of these clauses is
-- preserved on its own. The temporal proof of WorkCompletion uses them: the
-- rank of a pending index `i` is `indexValue i - indexValue firstq`.
invariant [firstq_begun] begun I ∧ ¬ done I → begun firstq
invariant [firstq_undone] begun I ∧ ¬ done I → ¬ done firstq
invariant [firstq_least] begun I ∧ ¬ done I → indexValue firstq ≤ indexValue I
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- Establish the invariant used in the temporal proof for every reachable state.
#shrink_vc_premises "results/TLAPS-Bench/proofs/split-queue/Premises.json"
#inveil_gen_theorems (certificate := HeadCorrect)

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [WorkCompletion]
  set_option veil.temporal.moduleAtoms true in
    temporal_named_invariants [firstq_begun, firstq_undone, firstq_least]
    tclear hInv
    tintro hFair i
    trcases hFair with ⟨hF1, hF2⟩
    -- From every rank value `indexValue i - indexValue firstq` of a pending `i`, the run reaches `done i`
    thave hProgress : ∀ m : Nat, ⌜ begun i ∧ ¬ done i ∧ (indexValue i - indexValue firstq).toNat = m ⌝ ↝ ⌜ done i ⌝ by
      tclear hInit
      tapply Lentil.leads_to_lattice (show WellFounded (· < ·) from Nat.lt_wfRel.wf)
      tintro m
      thave hSplit : ⌜ begun i ∧ ¬ done i ∧ (indexValue i - indexValue firstq).toNat = m ⌝ ⇒
          (⌜ begun i ∧ ¬ done i ∧ (indexValue i - indexValue firstq).toNat = m ∧ queue firstq ⌝ ∨
           ⌜ begun i ∧ ¬ done i ∧ (indexValue i - indexValue firstq).toNat = m ∧ ¬ queue firstq ⌝) by
        tclear * -
        tmonotone
        unveil_temporal
        grind
      tapply Lentil.leads_to_conseq_lhs hSplit
      tapply Lentil.leads_to_or_lhs'
      tsplit_ands
      -- The least pending index is queued: Recv1 takes it
      · tclear hF2 hSplit
        trevert hNext hF1
        tapply Lentil.wf1_original'
        tsplit_ands
        · tmonotone
          unveil_temporal
          obtain ⟨hb, hd, hm, hq⟩ := h
          have hinj := hass.2.1
          have hfb := h_firstq_begun i ⟨hb, hd⟩
          have hfd := h_firstq_undone i ⟨hb, hd⟩
          rcases h_1 with ⟨x, k, hlt, hif⟩ | ⟨x, hxb, hxd, hxmin, hxq, hif⟩ | ⟨x, hxb, hxd, hxmin, hxq, hif⟩ | ⟨hbeg, hdone, hque, hfq⟩
          · -- Send: firstq, queue firstq and the rank are unchanged
            left
            have hc : ∃ i', (¬x = i' → s.begun i' = true) ∧ ¬s.done i' = true := ⟨i, fun _ => hb, hd⟩
            rw [if_pos hc] at hif
            obtain ⟨y, hyb, hyd, hymin, hbeg, hdone, hque, hfq⟩ := hif
            have hli := hlt i hb
            have hlf := hlt _ hfb
            have hxi : ¬ x = i := fun h' => by rw [h'] at hli; exact lt_irrefl _ hli
            have hxf : ¬ x = s.firstq := fun h' => by rw [h'] at hlf; exact lt_irrefl _ hlf
            have hyx : ¬ x = y := by
              intro h'
              have h1 := hymin i (fun _ => hb) hd
              subst h'
              omega
            have h1 : th.indexValue y ≤ th.indexValue s.firstq := hymin _ (fun _ => hfb) hfd
            have h2 : th.indexValue s.firstq ≤ th.indexValue y := h_firstq_least y ⟨hyb hyx, hyd⟩
            have hyf : y = s.firstq := hinj _ _ (le_antisymm h1 h2)
            subst hyf
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [← hbeg i, if_neg hxi]; exact hb
            · rw [← hdone i]; exact hd
            · rw [← hfq]; exact hm
            · rw [← hfq, ← hque, if_neg hxf]; exact hq
          · -- Recv1: i is done, or the rank decreases
            right
            have hxf : x = s.firstq := hinj _ _ (le_antisymm (hxmin _ hfb hfd) (h_firstq_least x ⟨hxb, hxd⟩))
            by_cases hix : x = i
            · left
              split at hif
              · obtain ⟨y, -, -, -, -, hdone, -, -⟩ := hif
                have h' := hdone i
                rw [if_pos hix] at h'
                exact h'.symm
              · obtain ⟨-, hdone, -, -⟩ := hif
                have h' := hdone i
                rw [if_pos hix] at h'
                exact h'.symm
            · right
              have hc : ∃ i', s.begun i' = true ∧ ¬(¬x = i' → s.done i' = true) := ⟨i, hb, fun h' => hd (h' hix)⟩
              rw [if_pos hc] at hif
              obtain ⟨y, hyb, hyd, hymin, hbeg, hdone, -, hfq⟩ := hif
              have hyx : ¬ x = y := fun h' => hyd (fun h'' => absurd h' h'')
              have hyd' : ¬ s.done y = true := fun h' => hyd (fun _ => h')
              have h1 : th.indexValue y ≤ th.indexValue i := hymin i hb (fun h' => hd (h' hix))
              have h2 : th.indexValue s.firstq ≤ th.indexValue y := h_firstq_least y ⟨hyb, hyd'⟩
              have h3 : th.indexValue y ≠ th.indexValue s.firstq := fun h' => hyx (hxf.trans (hinj _ _ h').symm)
              have hi0 := hass.1 i
              refine ⟨(th.indexValue i - th.indexValue s'.firstq).toNat, ?_, ?_, ?_, rfl⟩
              · subst hfq; omega
              · rw [← hbeg i]; exact hb
              · rw [← hdone i, if_neg hix]; exact hd
          · -- Recv2: impossible, the least pending index is queued
            exfalso
            have hxf : x = s.firstq := hinj _ _ (le_antisymm (hxmin _ hfb hfd) (h_firstq_least x ⟨hxb, hxd⟩))
            rw [hxf] at hxq
            exact hxq hq
          · -- stutter
            left
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [← hbeg i]; exact hb
            · rw [← hdone i]; exact hd
            · rw [← hfq]; exact hm
            · rw [← hfq, ← hque]; exact hq
        · tmonotone
          unveil_temporal
          obtain ⟨hb, hd, hm, hq⟩ := h
          have hinj := hass.2.1
          have hfb := h_firstq_begun i ⟨hb, hd⟩
          have hfd := h_firstq_undone i ⟨hb, hd⟩
          obtain ⟨x, hxb, hxd, hxmin, hxq, hif⟩ := h_2
          have hxf : x = s.firstq := hinj _ _ (le_antisymm (hxmin _ hfb hfd) (h_firstq_least x ⟨hxb, hxd⟩))
          by_cases hix : x = i
          · left
            split at hif
            · obtain ⟨y, -, -, -, -, hdone, -, -⟩ := hif
              have h' := hdone i
              rw [if_pos hix] at h'
              exact h'.symm
            · obtain ⟨-, hdone, -, -⟩ := hif
              have h' := hdone i
              rw [if_pos hix] at h'
              exact h'.symm
          · right
            have hc : ∃ i', s.begun i' = true ∧ ¬(¬x = i' → s.done i' = true) := ⟨i, hb, fun h' => hd (h' hix)⟩
            rw [if_pos hc] at hif
            obtain ⟨y, hyb, hyd, hymin, hbeg, hdone, -, hfq⟩ := hif
            have hyx : ¬ x = y := fun h' => hyd (fun h'' => absurd h' h'')
            have hyd' : ¬ s.done y = true := fun h' => hyd (fun _ => h')
            have h1 : th.indexValue y ≤ th.indexValue i := hymin i hb (fun h' => hd (h' hix))
            have h2 : th.indexValue s.firstq ≤ th.indexValue y := h_firstq_least y ⟨hyb, hyd'⟩
            have h3 : th.indexValue y ≠ th.indexValue s.firstq := fun h' => hyx (hxf.trans (hinj _ _ h').symm)
            have hi0 := hass.1 i
            refine ⟨(th.indexValue i - th.indexValue s'.firstq).toNat, ?_, ?_, ?_, rfl⟩
            · subst hfq; omega
            · rw [← hbeg i]; exact hb
            · rw [← hdone i, if_neg hix]; exact hd
        · tmonotone
          unveil_temporal
          obtain ⟨hb, hd, -, hq⟩ := h
          refine ⟨s.firstq, h_firstq_begun i ⟨hb, hd⟩, h_firstq_undone i ⟨hb, hd⟩,
            fun j hj hj' => h_firstq_least j ⟨hj, hj'⟩, hq, ?_⟩
          intro hex
          obtain ⟨a, ha, hmin⟩ := exists_min_by_nonneg th.indexValue hass.1
            (fun j => s.begun j = true ∧ ¬(¬s.firstq = j → s.done j = true)) hex
          exact ⟨a, ha.1, ha.2, fun j hj hj' => hmin j ⟨hj, hj'⟩⟩
      -- The least pending index is not queued: Recv2 takes it
      · tclear hF1 hSplit
        trevert hNext hF2
        tapply Lentil.wf1_original'
        tsplit_ands
        · tmonotone
          unveil_temporal
          obtain ⟨hb, hd, hm, hq⟩ := h
          have hinj := hass.2.1
          have hfb := h_firstq_begun i ⟨hb, hd⟩
          have hfd := h_firstq_undone i ⟨hb, hd⟩
          rcases h_1 with ⟨x, k, hlt, hif⟩ | ⟨x, hxb, hxd, hxmin, hxq, hif⟩ | ⟨x, hxb, hxd, hxmin, hxq, hif⟩ | ⟨hbeg, hdone, hque, hfq⟩
          · -- Send: firstq, queue firstq and the rank are unchanged
            left
            have hc : ∃ i', (¬x = i' → s.begun i' = true) ∧ ¬s.done i' = true := ⟨i, fun _ => hb, hd⟩
            rw [if_pos hc] at hif
            obtain ⟨y, hyb, hyd, hymin, hbeg, hdone, hque, hfq⟩ := hif
            have hli := hlt i hb
            have hlf := hlt _ hfb
            have hxi : ¬ x = i := fun h' => by rw [h'] at hli; exact lt_irrefl _ hli
            have hxf : ¬ x = s.firstq := fun h' => by rw [h'] at hlf; exact lt_irrefl _ hlf
            have hyx : ¬ x = y := by
              intro h'
              have h1 := hymin i (fun _ => hb) hd
              subst h'
              omega
            have h1 : th.indexValue y ≤ th.indexValue s.firstq := hymin _ (fun _ => hfb) hfd
            have h2 : th.indexValue s.firstq ≤ th.indexValue y := h_firstq_least y ⟨hyb hyx, hyd⟩
            have hyf : y = s.firstq := hinj _ _ (le_antisymm h1 h2)
            subst hyf
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [← hbeg i, if_neg hxi]; exact hb
            · rw [← hdone i]; exact hd
            · rw [← hfq]; exact hm
            · rw [← hfq, ← hque, if_neg hxf]; exact hq
          · -- Recv1: impossible, the least pending index is not queued
            exfalso
            have hxf : x = s.firstq := hinj _ _ (le_antisymm (hxmin _ hfb hfd) (h_firstq_least x ⟨hxb, hxd⟩))
            rw [hxf] at hxq
            exact hq hxq
          · -- Recv2: i is done, or the rank decreases
            right
            have hxf : x = s.firstq := hinj _ _ (le_antisymm (hxmin _ hfb hfd) (h_firstq_least x ⟨hxb, hxd⟩))
            by_cases hix : x = i
            · left
              split at hif
              · obtain ⟨y, -, -, -, -, hdone, -, -⟩ := hif
                have h' := hdone i
                rw [if_pos hix] at h'
                exact h'.symm
              · obtain ⟨-, hdone, -, -⟩ := hif
                have h' := hdone i
                rw [if_pos hix] at h'
                exact h'.symm
            · right
              have hc : ∃ i', s.begun i' = true ∧ ¬(¬x = i' → s.done i' = true) := ⟨i, hb, fun h' => hd (h' hix)⟩
              rw [if_pos hc] at hif
              obtain ⟨y, hyb, hyd, hymin, hbeg, hdone, -, hfq⟩ := hif
              have hyx : ¬ x = y := fun h' => hyd (fun h'' => absurd h' h'')
              have hyd' : ¬ s.done y = true := fun h' => hyd (fun _ => h')
              have h1 : th.indexValue y ≤ th.indexValue i := hymin i hb (fun h' => hd (h' hix))
              have h2 : th.indexValue s.firstq ≤ th.indexValue y := h_firstq_least y ⟨hyb, hyd'⟩
              have h3 : th.indexValue y ≠ th.indexValue s.firstq := fun h' => hyx (hxf.trans (hinj _ _ h').symm)
              have hi0 := hass.1 i
              refine ⟨(th.indexValue i - th.indexValue s'.firstq).toNat, ?_, ?_, ?_, rfl⟩
              · subst hfq; omega
              · rw [← hbeg i]; exact hb
              · rw [← hdone i, if_neg hix]; exact hd
          · -- stutter
            left
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [← hbeg i]; exact hb
            · rw [← hdone i]; exact hd
            · rw [← hfq]; exact hm
            · rw [← hfq, ← hque]; exact hq
        · tmonotone
          unveil_temporal
          obtain ⟨hb, hd, hm, hq⟩ := h
          have hinj := hass.2.1
          have hfb := h_firstq_begun i ⟨hb, hd⟩
          have hfd := h_firstq_undone i ⟨hb, hd⟩
          obtain ⟨x, hxb, hxd, hxmin, hxq, hif⟩ := h_2
          have hxf : x = s.firstq := hinj _ _ (le_antisymm (hxmin _ hfb hfd) (h_firstq_least x ⟨hxb, hxd⟩))
          by_cases hix : x = i
          · left
            split at hif
            · obtain ⟨y, -, -, -, -, hdone, -, -⟩ := hif
              have h' := hdone i
              rw [if_pos hix] at h'
              exact h'.symm
            · obtain ⟨-, hdone, -, -⟩ := hif
              have h' := hdone i
              rw [if_pos hix] at h'
              exact h'.symm
          · right
            have hc : ∃ i', s.begun i' = true ∧ ¬(¬x = i' → s.done i' = true) := ⟨i, hb, fun h' => hd (h' hix)⟩
            rw [if_pos hc] at hif
            obtain ⟨y, hyb, hyd, hymin, hbeg, hdone, -, hfq⟩ := hif
            have hyx : ¬ x = y := fun h' => hyd (fun h'' => absurd h' h'')
            have hyd' : ¬ s.done y = true := fun h' => hyd (fun _ => h')
            have h1 : th.indexValue y ≤ th.indexValue i := hymin i hb (fun h' => hd (h' hix))
            have h2 : th.indexValue s.firstq ≤ th.indexValue y := h_firstq_least y ⟨hyb, hyd'⟩
            have h3 : th.indexValue y ≠ th.indexValue s.firstq := fun h' => hyx (hxf.trans (hinj _ _ h').symm)
            have hi0 := hass.1 i
            refine ⟨(th.indexValue i - th.indexValue s'.firstq).toNat, ?_, ?_, ?_, rfl⟩
            · subst hfq; omega
            · rw [← hbeg i]; exact hb
            · rw [← hdone i, if_neg hix]; exact hd
        · tmonotone
          unveil_temporal
          obtain ⟨hb, hd, -, hq⟩ := h
          refine ⟨s.firstq, h_firstq_begun i ⟨hb, hd⟩, h_firstq_undone i ⟨hb, hd⟩,
            fun j hj hj' => h_firstq_least j ⟨hj, hj'⟩, hq, ?_⟩
          intro hex
          obtain ⟨a, ha, hmin⟩ := exists_min_by_nonneg th.indexValue hass.1
            (fun j => s.begun j = true ∧ ¬(¬s.firstq = j → s.done j = true)) hex
          exact ⟨a, ha.1, ha.2, fun j hj hj' => hmin j ⟨hj, hj'⟩⟩
    -- Every begun index is done, or pending at some rank
    thave hCover : ⌜ begun i ⌝ ⇒
        (⌜ done i ⌝ ∨ ∃ m : Nat, ⌜ begun i ∧ ¬ done i ∧ (indexValue i - indexValue firstq).toNat = m ⌝) by
      tclear * -
      tmonotone
      unveil_temporal
      by_cases hd : s.done i = true
      · exact Or.inl hd
      · exact Or.inr ⟨_, h, hd, rfl⟩
    tapply Lentil.leads_to_conseq_lhs hCover
    tapply Lentil.leads_to_or_lhs'
    tsplit_ands
    · tapply Lentil.leads_to_refl
    · tapply Lentil.leads_to_exists_lhs' hProgress

end IvySplitQueue
