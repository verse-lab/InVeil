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

/-! Translation of `EWD840_proof/EWD840.tla` (the model and
    `TerminationDetection`), re-exported by `EWD840_proofDefs.tla` and asserted
    as theorem `Safety` in `EWD840_proof.tla`.

    `Node == 0 .. N-1` is the sort `node`, with a bijection to the source
    indices. -/
veil module Ewd840Proof

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type node

enum colorT = {white, black}

-- CONSTANT N; ASSUME N \in Nat \ {0}
immutable individual numNodes : Nat
immutable function indexOf : node → Nat
immutable function nodeAt : Nat → node

relation active : node → Bool
function color : node → colorT
individual tpos : node
individual tcolor : colorT

#gen_state

assumption [n_positive] numNodes ≥ 1
assumption [index_range] ∀ n : node, indexOf n < numNodes
assumption [index_section] ∀ i : Nat, i < numNodes → indexOf (nodeAt i) = i
assumption [index_retraction] ∀ n : node, nodeAt (indexOf n) = n

-- Init: active \in [Node -> BOOLEAN], color \in [Node -> Color],
--       tpos \in Node, tcolor = "black"
after_init {
  active I := *
  color I := *
  tpos := *
  tcolor := black
}

action InitiateProbe {
  require tpos = nodeAt 0
  require tcolor = black ∨ color (nodeAt 0) = black
  tpos := nodeAt (numNodes - 1)
  tcolor := white
  color (nodeAt 0) := white
}

-- `System`'s `PassToken(i)` for a node other than the initiator.
action PassToken (i : node) {
  require i ≠ nodeAt 0 ∧ tpos = i
  require ¬ active i ∨ color i = black ∨ tcolor = black
  tpos := nodeAt (indexOf i - 1)
  tcolor := if color i = black then black else tcolor
  color i := white
}

action SendMsg (i j : node) {
  require active i ∧ j ≠ i
  active j := true
  if indexOf j > indexOf i then
    color i := black
}

action Deactivate (i : node) {
  require active i
  active i := false
}

-- terminationDetected == tpos = 0 /\ tcolor = "white"
--                        /\ color[0] = "white" /\ ~ active[0]
-- TerminationDetection == terminationDetected => \A i \in Node : ~ active[i]
safety [TerminationDetection]
  (tpos = nodeAt 0 ∧ tcolor = white ∧ color (nodeAt 0) = white ∧ ¬ active (nodeAt 0)) →
    ∀ i : node, ¬ active i

action stutter { pure () }
-- TD substitutes the flags and activity map below for the detector state.
macro "ewd840Field% " st:ident field:ident : term => do
  let projection := Lean.mkIdent (`Ewd840Proof.State ++ field.getId)
  let label := Lean.mkIdent (`Ewd840Proof.State.Label ++ field.getId)
  let representation := Lean.mkIdent `χ_rep
  `(($representation $label).get ($projection (IsSubStateOf.getFrom $st)))

temporal (only := verify) [TDRefinement]
  (let running := fun (s : σ) => ewd840Field% s active
   let detected := fun (s : σ) =>
     (ewd840Field% s tpos) = nodeAt 0 ∧ (ewd840Field% s tcolor) = white ∧
       (ewd840Field% s color) (nodeAt 0) = white ∧ (running s) (nodeAt 0) = false
   let terminated := fun s => ∀ i : node, (running s) i = false
   let detect := fun before after => running before = running after ∧
     terminated before ∧ ¬ detected before ∧ detected after
   let targetStep := fun before after =>
     (running before = running after ∧ (detected before ↔ detected after)) ∨
     detect before after ∨
     (∃ i : node, (running before) i = true ∧
       (∀ j : node, (running after) j = if j = i then false else (running before) j) ∧
       ((detected after ↔ detected before) ∨ (detected after ↔ terminated after))) ∨
     (∃ i j : node, (running before) i = true ∧
       (∀ k : node, (running after) k = if k = j then true else (running before) k) ∧
       (detected after ↔ detected before))
   let sourceSystem := fun before after =>
     (InitiateProbe before after ∨ ∃ i : node, PassToken i before after) ∧
       ((ewd840Field% before tpos) ≠ (ewd840Field% after tpos) ∨
        (ewd840Field% before tcolor) ≠ (ewd840Field% after tcolor) ∨
        (ewd840Field% before color) ≠ (ewd840Field% after color))
   let targetEnabled := Lentil.state_pred fun s => terminated s ∧ ¬ detected s
   let targetInit := Lentil.state_pred fun s => detected s → terminated s
   [tlfml| 𝒲ℱ sourceSystem →
     targetInit ∧
       □ ⟨targetStep⟩ ∧
       ((◇ □ targetEnabled) → □ ◇ ⟨detect⟩)])

-- lemma module EwdStage
section
/-- A WF1 step of a lattice stage `P ∧ ¬ D ∧ r = m`: either the target `D`
  holds, or the stage value strictly drops. -/
theorem ewd_stage_step {P D : Prop} {r m : Nat} (hP : P) (h : ¬ D → r < m) :
    (P ∧ ¬ D ∧ r = m) ∨ D ∨ ∃ x, x < m ∧ (P ∧ ¬ D ∧ r = x) := by
  by_cases hD : D
  · exact Or.inr (Or.inl hD)
  · exact Or.inr (Or.inr ⟨r, h hD, hP, hD, rfl⟩)

/-- The same, for the fair-step obligation of WF1 (no stuttering disjunct). -/
theorem ewd_stage_step' {P D : Prop} {r m : Nat} (hP : P) (h : ¬ D → r < m) :
    D ∨ ∃ x, x < m ∧ (P ∧ ¬ D ∧ r = x) := by
  by_cases hD : D
  · exact Or.inl hD
  · exact Or.inr ⟨r, h hD, hP, hD, rfl⟩
end

-- Dijkstra's EWD840 invariant: either every node past the token (higher index
-- than tpos) is passive, or some node at or before the token is black, or the
-- token itself is black.  Motivation (protocol argument, not an observed CTI):
-- TerminationDetection alone is not inductive, since PassToken can bring a white
-- token to node 0 while a node the token already passed is still active.
invariant [token_inv] (∀ K : node, indexOf tpos < indexOf K → ¬ active K) ∨ (∃ J : node, indexOf J ≤ indexOf tpos ∧ color J = black) ∨ tcolor = black

-- The safety property follows in one state from token_inv and the index
-- bijection assumptions.
derive [TerminationDetection] from [token_inv]
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- lemma module EwdRank
section
/-- Rank for the EWD840 liveness argument once every node is passive.
  Phase 3 (every node white and the token white): the token position.
  Phase 2 (every node the token has passed is white, and node 0 is white): N + position.
  Phase 1 (anything else): 2N + position.
  Every non-detecting probe step (InitiateProbe / PassToken) strictly lowers it. -/
noncomputable def ewdRank {α β : Type} (n : Nat) (idx : α → Nat) (z : α) (w : β)
    (color : α → β) (tpos : α) (tcolor : β) : Nat := by
  classical
  exact if (∀ k, color k = w) ∧ tcolor = w then idx tpos
    else if (∀ k, idx tpos < idx k → color k = w) ∧ color z = w then n + idx tpos
    else 2 * n + idx tpos
end

-- lemma module EwdRankFacts
section
theorem ewdRank_phase3 {α β : Type} (n : Nat) (idx : α → Nat) (z : α) (w : β)
    (color : α → β) (tpos : α) (tcolor : β)
    (h : (∀ k, color k = w) ∧ tcolor = w) :
    ewdRank n idx z w color tpos tcolor = idx tpos := by
  unfold ewdRank
  rw [if_pos h]

theorem ewdRank_phase2 {α β : Type} (n : Nat) (idx : α → Nat) (z : α) (w : β)
    (color : α → β) (tpos : α) (tcolor : β)
    (h3 : ¬ ((∀ k, color k = w) ∧ tcolor = w))
    (h : (∀ k, idx tpos < idx k → color k = w) ∧ color z = w) :
    ewdRank n idx z w color tpos tcolor = n + idx tpos := by
  unfold ewdRank
  rw [if_neg h3, if_pos h]

theorem ewdRank_phase1 {α β : Type} (n : Nat) (idx : α → Nat) (z : α) (w : β)
    (color : α → β) (tpos : α) (tcolor : β)
    (h3 : ¬ ((∀ k, color k = w) ∧ tcolor = w))
    (h : ¬ ((∀ k, idx tpos < idx k → color k = w) ∧ color z = w)) :
    ewdRank n idx z w color tpos tcolor = 2 * n + idx tpos := by
  unfold ewdRank
  rw [if_neg h3, if_neg h]

theorem ewdRank_le {α β : Type} (n : Nat) (idx : α → Nat) (z : α) (w : β)
    (color : α → β) (tpos : α) (tcolor : β) :
    ewdRank n idx z w color tpos tcolor ≤ 2 * n + idx tpos := by
  by_cases h3 : ((∀ k, color k = w) ∧ tcolor = w)
  · rw [ewdRank_phase3 n idx z w color tpos tcolor h3]; omega
  · by_cases h : ((∀ k, idx tpos < idx k → color k = w) ∧ color z = w)
    · rw [ewdRank_phase2 n idx z w color tpos tcolor h3 h]; omega
    · rw [ewdRank_phase1 n idx z w color tpos tcolor h3 h]

theorem ewdRank_le_phase2 {α β : Type} (n : Nat) (idx : α → Nat) (z : α) (w : β)
    (color : α → β) (tpos : α) (tcolor : β)
    (h : (∀ k, idx tpos < idx k → color k = w) ∧ color z = w)
    (hrange : ∀ k, idx k < n) :
    ewdRank n idx z w color tpos tcolor ≤ n + idx tpos := by
  by_cases h3 : ((∀ k, color k = w) ∧ tcolor = w)
  · rw [ewdRank_phase3 n idx z w color tpos tcolor h3]
    have := hrange tpos
    omega
  · rw [ewdRank_phase2 n idx z w color tpos tcolor h3 h]

theorem ewdRank_initiate {α β : Type} [DecidableEq α] [DecidableEq β] (n : Nat) (idx : α → Nat) (nodeAt : Nat → α)
    (w b : β) (color color' : α → β) (tpos tpos' : α) (tcolor tcolor' : β)
    (hn : n ≥ 1) (hrange : ∀ k, idx k < n) (hsec : ∀ i, i < n → idx (nodeAt i) = i)
    (hret : ∀ k, nodeAt (idx k) = k) (hbw : b ≠ w)
    (htpos : tpos = nodeAt 0) (hguard : tcolor = b ∨ color (nodeAt 0) = b)
    (hcolor' : ∀ x, (if nodeAt 0 = x then w else color x) = color' x)
    (htpos' : nodeAt (n - 1) = tpos') (htc' : w = tcolor') :
    ewdRank n idx (nodeAt 0) w color' tpos' tcolor' < ewdRank n idx (nodeAt 0) w color tpos tcolor := by
  have hz : idx (nodeAt 0) = 0 := hsec 0 (by omega)
  have hit : idx tpos = 0 := by rw [htpos]; exact hz
  have hit' : idx tpos' = n - 1 := by rw [← htpos']; exact hsec (n - 1) (by omega)
  have hcz : color' (nodeAt 0) = w := by
    rw [← hcolor']; simp
  have hnot3 : ¬ ((∀ k, color k = w) ∧ tcolor = w) := by
    rintro ⟨h1, h2⟩
    rcases hguard with h | h
    · exact hbw (h.symm.trans h2)
    · exact hbw (h.symm.trans (h1 _))
  by_cases h2 : ((∀ k, idx tpos < idx k → color k = w) ∧ color (nodeAt 0) = w)
  · rw [ewdRank_phase2 n idx _ w color tpos tcolor hnot3 h2]
    have h3' : ((∀ k, color' k = w) ∧ tcolor' = w) := by
      refine ⟨fun k => ?_, htc'.symm⟩
      rw [← hcolor' k]
      by_cases hk : nodeAt 0 = k
      · simp [hk]
      · rw [if_neg hk]
        apply h2.1
        have : idx k ≠ 0 := by
          intro h0
          apply hk
          rw [← hret k, h0]
        omega
    rw [ewdRank_phase3 n idx _ w color' tpos' tcolor' h3', hit']
    omega
  · rw [ewdRank_phase1 n idx _ w color tpos tcolor hnot3 h2]
    have h2' : ((∀ k, idx tpos' < idx k → color' k = w) ∧ color' (nodeAt 0) = w) := by
      refine ⟨fun k hk => ?_, hcz⟩
      have := hrange k
      omega
    have := ewdRank_le_phase2 n idx _ w color' tpos' tcolor' h2' hrange
    omega

theorem ewdRank_pass {α β : Type} [DecidableEq α] [DecidableEq β] (n : Nat) (idx : α → Nat) (nodeAt : Nat → α)
    (w b : β) (color color' : α → β) (tpos tpos' : α) (tcolor tcolor' : β) (i : α)
    (hn : n ≥ 1) (hrange : ∀ k, idx k < n) (hsec : ∀ i, i < n → idx (nodeAt i) = i)
    (hret : ∀ k, nodeAt (idx k) = k) (hbw : b ≠ w)
    (hi : ¬ i = nodeAt 0) (hti : tpos = i)
    (hcolor' : ∀ x, (if i = x then w else color x) = color' x)
    (htpos' : nodeAt (idx i - 1) = tpos')
    (htc' : (if color i = b then b else tcolor) = tcolor') :
    ewdRank n idx (nodeAt 0) w color' tpos' tcolor' < ewdRank n idx (nodeAt 0) w color tpos tcolor := by
  have hz : idx (nodeAt 0) = 0 := hsec 0 (by omega)
  have hi1 : idx i ≥ 1 := by
    by_contra h0
    apply hi
    rw [← hret i]
    have : idx i = 0 := by omega
    rw [this]
  have hit : idx tpos = idx i := by rw [hti]
  have hirange := hrange i
  have hit' : idx tpos' = idx i - 1 := by rw [← htpos']; exact hsec _ (by omega)
  have hci : color' i = w := by rw [← hcolor' i]; simp
  have hcz : color' (nodeAt 0) = color (nodeAt 0) := by
    rw [← hcolor', if_neg (fun h => hi h)]
  by_cases h3 : ((∀ k, color k = w) ∧ tcolor = w)
  · have h3' : ((∀ k, color' k = w) ∧ tcolor' = w) := by
      refine ⟨fun k => ?_, ?_⟩
      · rw [← hcolor' k]
        by_cases hk : i = k
        · simp [hk]
        · rw [if_neg hk]; exact h3.1 k
      · rw [← htc']
        have : ¬ color i = b := by
          intro h; exact hbw (h.symm.trans (h3.1 i))
        rw [if_neg this]; exact h3.2
    rw [ewdRank_phase3 n idx _ w color tpos tcolor h3, ewdRank_phase3 n idx _ w color' tpos' tcolor' h3', hit, hit']
    omega
  · by_cases h2 : ((∀ k, idx tpos < idx k → color k = w) ∧ color (nodeAt 0) = w)
    · rw [ewdRank_phase2 n idx _ w color tpos tcolor h3 h2]
      have h2' : ((∀ k, idx tpos' < idx k → color' k = w) ∧ color' (nodeAt 0) = w) := by
        refine ⟨fun k hk => ?_, by rw [hcz]; exact h2.2⟩
        rw [← hcolor' k]
        by_cases hik : i = k
        · simp [hik]
        · rw [if_neg hik]
          apply h2.1
          have hne : idx k ≠ idx i := by
            intro he
            apply hik
            rw [← hret k, he, hret i]
          rw [hit]
          rw [hit'] at hk
          omega
      have := ewdRank_le_phase2 n idx _ w color' tpos' tcolor' h2' hrange
      rw [hit]
      rw [hit'] at this
      omega
    · rw [ewdRank_phase1 n idx _ w color tpos tcolor h3 h2]
      have := ewdRank_le n idx (nodeAt 0) w color' tpos' tcolor'
      rw [hit]
      rw [hit'] at this
      omega
end

#shrink_vc_premises "results/TLAPS-Bench/proofs/ewd840/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end Ewd840Proof
