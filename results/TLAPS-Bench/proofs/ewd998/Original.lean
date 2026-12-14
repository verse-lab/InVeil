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

/-! Translation of `EWD998_proof/EWD998.tla`
    (re-exported by `EWD998_proofDefs.tla`) and its `TerminationDetection`
    property, asserted as theorem `TerminationDetectionInv` in
    `EWD998_proof.tla`.

    The node carrier is bijective to `0..N-1`. The pending snapshot
    carries the integer payload counts. Its total is specified by the
    empty snapshot and point-update equations. -/
veil module Ewd998EWD998

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type node
type pendingState
enum colorT = {white, black}

-- CONSTANT N; ASSUME N \in Nat \ {0}
immutable individual numNodes : Nat
immutable function indexOf : node → Nat
immutable function nodeAt : Nat → node

immutable individual noPending : pendingState
immutable function pendingAt : pendingState → node → Int
immutable function setPending : pendingState → node → Int → pendingState
immutable function pendingTotal : pendingState → Int

relation active : node → Bool
function color : node → colorT
function counter : node → Int
individual payloads : pendingState
-- token \in [pos : Node, q : Int, color : Color]
individual tokPos : node
individual tokQ : Int
individual tokColor : colorT

#gen_state

assumption [n_positive] numNodes ≥ 1
assumption [index_range] ∀ n : node, indexOf n < numNodes
assumption [index_section] ∀ i : Nat, i < numNodes → indexOf (nodeAt i) = i
assumption [index_retraction] ∀ n : node, nodeAt (indexOf n) = n

assumption [pendingExtensional] ∀ p q : pendingState,
  (∀ i : node, pendingAt p i = pendingAt q i) → p = q
assumption [pendingInitiallyZero] ∀ i : node, pendingAt noPending i = (0 : Int)
assumption [pendingEmptyTotal] pendingTotal noPending = (0 : Int)
assumption [pendingSetRead] ∀ (p : pendingState) (i j : node) (v : Int),
  pendingAt (setPending p i v) j = if j = i then v else pendingAt p j
assumption [pendingSetTotal] ∀ (p : pendingState) (i : node) (v : Int),
  pendingTotal (setPending p i v) = pendingTotal p + v - pendingAt p i

ghost function pending (i : node) : Int := pendingAt payloads i
ghost function B : Int := pendingTotal payloads

-- Init: active \in [Node -> BOOLEAN], color \in [Node -> Color],
--       counter = 0, pending = 0,
--       token \in [pos : Node, q : {0}, color : {"black"}]
after_init {
  active I := *
  color I := *
  counter I := (0 : Int)
  payloads := noPending
  tokPos := *
  tokQ := (0 : Int)
  tokColor := black
}

action InitiateProbe {
  require tokPos = nodeAt 0
  require tokColor = black ∨ color (nodeAt 0) = black ∨ counter (nodeAt 0) + tokQ > (0 : Int)
  tokPos := nodeAt (numNodes - 1)
  tokQ := (0 : Int)
  tokColor := white
  color (nodeAt 0) := white
}

-- `System`'s `\E i \in Node \ {0} : PassToken(i)`
action PassToken {
  require ∃ i : node, i ≠ nodeAt 0 ∧ ¬ active i ∧ tokPos = i
  let i :| i ≠ nodeAt 0 ∧ ¬ active i ∧ tokPos = i
  tokPos := nodeAt (indexOf i - 1)
  tokQ := tokQ + counter i
  tokColor := if color i = black then black else tokColor
  color i := white
}

-- `\E i \in Node : SendMsg(i)`, with SendMsg's `\E j \in Node \ {i}`.
action SendMsg {
  require ∃ i j : node, active i ∧ j ≠ i
  let i :| active i ∧ ∃ j : node, j ≠ i
  let j :| j ≠ i
  counter i := counter i + (1 : Int)
  payloads := setPending payloads j (pending j + (1 : Int))
}

-- `\E i \in Node : RecvMsg(i)`
action RecvMsg {
  require ∃ i : node, pending i > (0 : Int)
  let i :| pending i > (0 : Int)
  payloads := setPending payloads i (pending i - (1 : Int))
  counter i := counter i - (1 : Int)
  color i := black
  active i := true
}

-- `\E i \in Node : Deactivate(i)`
action Deactivate {
  require ∃ i : node, active i
  let i :| active i
  active i := false
}

-- terminationDetected == token.pos = 0 /\ token.color = "white"
--   /\ token.q + counter[0] = 0 /\ color[0] = "white" /\ ~ active[0]
-- Termination == (\A i \in Node : ~ active[i]) /\ B = 0
-- TerminationDetection == terminationDetected => Termination
safety [TerminationDetection]
  (tokPos = nodeAt 0 ∧ tokColor = white ∧ tokQ + counter (nodeAt 0) = (0 : Int) ∧
     color (nodeAt 0) = white ∧ ¬ active (nodeAt 0)) →
    ((∀ i : node, ¬ active i) ∧ B = (0 : Int))

action stutter { pure () }
-- TD observes the active map, pending counts, and derived detection flag.
macro "ewd998Field% " st:ident field:ident : term => do
  let projection := Lean.mkIdent (`Ewd998EWD998.State ++ field.getId)
  let label := Lean.mkIdent (`Ewd998EWD998.State.Label ++ field.getId)
  let representation := Lean.mkIdent `χ_rep
  `(($representation $label).get ($projection (IsSubStateOf.getFrom $st)))

temporal (only := verify) [TDRefinement]
  (let running := fun (s : σ) => ewd998Field% s active
   let count := fun (s : σ) => pendingAt (ewd998Field% s payloads)
   let detected := fun (s : σ) =>
     (ewd998Field% s tokPos) = nodeAt 0 ∧ (ewd998Field% s tokColor) = white ∧
       (ewd998Field% s tokQ) + (ewd998Field% s counter) (nodeAt 0) = (0 : Int) ∧
       (ewd998Field% s color) (nodeAt 0) = white ∧ (running s) (nodeAt 0) = false
   let terminated := fun s => ∀ i : node, (running s) i = false ∧ (count s) i = 0
   let detect := fun before after => running before = running after ∧ count before = count after ∧
     terminated before ∧ ¬ detected before ∧ detected after
   let targetStep := fun before after =>
     (running before = running after ∧ count before = count after ∧
       (detected before ↔ detected after)) ∨ detect before after ∨
     (∃ i : node, (running before) i = true ∧ count before = count after ∧
       (∀ j : node, (running after) j = if j = i then false else (running before) j) ∧
       ((detected after ↔ detected before) ∨ (detected after ↔ terminated after))) ∨
     (∃ i j : node, (running before) i = true ∧ running before = running after ∧
       (∀ k : node, (count after) k = (count before) k + if k = j then 1 else 0) ∧
       (detected after ↔ detected before)) ∨
     (∃ i : node, (count before) i > 0 ∧
       (∀ j : node, (running after) j = if j = i then true else (running before) j) ∧
       (∀ j : node, (count after) j = (count before) j - if j = i then 1 else 0) ∧
       (detected after ↔ detected before))
   let sourceSystem := fun before after =>
     (InitiateProbe before after ∨ PassToken before after) ∧
       ((ewd998Field% before tokPos) ≠ (ewd998Field% after tokPos) ∨
        (ewd998Field% before tokColor) ≠ (ewd998Field% after tokColor) ∨
        (ewd998Field% before tokQ) ≠ (ewd998Field% after tokQ) ∨
        (ewd998Field% before color) ≠ (ewd998Field% after color))
   let targetInit := Lentil.state_pred fun s => (∀ i : node, (count s) i = 0) ∧
     (detected s → terminated s)
   let targetEnabled := Lentil.state_pred fun s => terminated s ∧ ¬ detected s
   [tlfml| 𝒲ℱ sourceSystem → targetInit ∧ □ ⟨targetStep⟩ ∧
     ((◇ □ targetEnabled) → □ ◇ ⟨detect⟩)])

-- lemma module EwdSumLemmas
section
theorem sumRange_succ (f : Nat → Int) (n : Nat) :
    ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
  simp [List.range_succ]

theorem sumRange_congr (f g : Nat → Int) (n : Nat) (h : ∀ k, k < n → f k = g k) :
    ((List.range n).map f).sum = ((List.range n).map g).sum := by
  congr 1
  apply List.map_congr_left
  intro k hk
  exact h k (List.mem_range.mp hk)

theorem sumRange_nonneg (f : Nat → Int) (n : Nat) (hf : ∀ k, k < n → 0 ≤ f k) :
    0 ≤ ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sumRange_succ]
    have := ih (fun k hk => hf k (by omega))
    have := hf n (by omega)
    omega

theorem sumRange_single_le (f : Nat → Int) (n : Nat) (hf : ∀ k, k < n → 0 ≤ f k)
    (m : Nat) (hm : m < n) : f m ≤ ((List.range n).map f).sum := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumRange_succ]
    have hsum := sumRange_nonneg f n (fun k hk => hf k (by omega))
    by_cases hmn : m < n
    · have := ih (fun k hk => hf k (by omega)) hmn
      have := hf n (by omega)
      omega
    · have : m = n := by omega
      subst this
      omega

theorem sumRange_point_update {node : Type} [DecidableEq node]
    (numNodes : Nat) (indexOf : node → Nat) (nodeAt : Nat → node)
    (h_index_section : ∀ i : Nat, i < numNodes → indexOf (nodeAt i) = i)
    (h_index_retraction : ∀ n : node, nodeAt (indexOf n) = n)
    (c : node → Int) (i : node) (v : Int) (n : Nat) (hn : n ≤ numNodes) :
    ((List.range n).map (fun m => if i = nodeAt m then v else c (nodeAt m))).sum =
      ((List.range n).map (fun m => c (nodeAt m))).sum + (if indexOf i < n then v - c i else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, ih (by omega)]
    by_cases hi : i = nodeAt n
    · have hidx : indexOf i = n := by
        rw [hi]; exact h_index_section n (by omega)
      have hc : c (nodeAt n) = c i := by rw [hi]
      rw [if_pos hi, if_neg (show ¬ (indexOf i < n) by omega),
        if_pos (show indexOf i < n + 1 by omega), hc]
      omega
    · have hidx : indexOf i ≠ n := by
        intro h
        apply hi
        rw [← h, h_index_retraction]
      rw [if_neg hi]
      by_cases hlt : indexOf i < n
      · rw [if_pos hlt, if_pos (show indexOf i < n + 1 by omega)]
        omega
      · rw [if_neg hlt, if_neg (show ¬ (indexOf i < n + 1) by omega)]
        omega

theorem pendingTotal_eq_sum {node pendingState : Type} [DecidableEq node]
    (numNodes : Nat) (indexOf : node → Nat) (nodeAt : Nat → node)
    (noPending : pendingState) (pendingAt : pendingState → node → Int)
    (setPending : pendingState → node → Int → pendingState) (pendingTotal : pendingState → Int)
    (h_index_range : ∀ n : node, indexOf n < numNodes)
    (h_index_section : ∀ i : Nat, i < numNodes → indexOf (nodeAt i) = i)
    (h_index_retraction : ∀ n : node, nodeAt (indexOf n) = n)
    (h_pendingExtensional : ∀ p q : pendingState, (∀ i : node, pendingAt p i = pendingAt q i) → p = q)
    (h_pendingInitiallyZero : ∀ i : node, pendingAt noPending i = 0)
    (h_pendingEmptyTotal : pendingTotal noPending = 0)
    (h_pendingSetRead : ∀ (p : pendingState) (i j : node) (v : Int),
      pendingAt (setPending p i v) j = if j = i then v else pendingAt p j)
    (h_pendingSetTotal : ∀ (p : pendingState) (i : node) (v : Int),
      pendingTotal (setPending p i v) = pendingTotal p + v - pendingAt p i)
    (p : pendingState) :
    pendingTotal p = ((List.range numNodes).map (fun m => pendingAt p (nodeAt m))).sum := by
  have key : ∀ k, k ≤ numNodes → ∃ q : pendingState,
      (∀ j, pendingAt q j = if indexOf j < k then pendingAt p j else 0) ∧
      pendingTotal q = ((List.range k).map (fun m => pendingAt p (nodeAt m))).sum := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨noPending, ?_, ?_⟩
      · intro j; simp [h_pendingInitiallyZero]
      · simp [h_pendingEmptyTotal]
    | succ k ih =>
      intro hk
      obtain ⟨q, hq1, hq2⟩ := ih (by omega)
      have hk' : indexOf (nodeAt k) = k := h_index_section k (by omega)
      refine ⟨setPending q (nodeAt k) (pendingAt p (nodeAt k)), ?_, ?_⟩
      · intro j
        rw [h_pendingSetRead, hq1]
        by_cases hj : j = nodeAt k
        · subst hj
          rw [if_pos rfl, if_pos (by omega)]
        · have hne : indexOf j ≠ k := by
            intro h; apply hj; rw [← h, h_index_retraction]
          rw [if_neg hj]
          by_cases hlt : indexOf j < k
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
      · rw [h_pendingSetTotal, hq2, sumRange_succ, hq1, if_neg (by omega)]
        omega
  obtain ⟨q, hq1, hq2⟩ := key numNodes (le_refl _)
  have : q = p := by
    apply h_pendingExtensional
    intro j
    rw [hq1, if_pos (h_index_range j)]
  rw [← hq2, this]

theorem pendingAt_le_total {node pendingState : Type} [DecidableEq node]
    (numNodes : Nat) (indexOf : node → Nat) (nodeAt : Nat → node)
    (noPending : pendingState) (pendingAt : pendingState → node → Int)
    (setPending : pendingState → node → Int → pendingState) (pendingTotal : pendingState → Int)
    (h_index_range : ∀ n : node, indexOf n < numNodes)
    (h_index_section : ∀ i : Nat, i < numNodes → indexOf (nodeAt i) = i)
    (h_index_retraction : ∀ n : node, nodeAt (indexOf n) = n)
    (h_pendingExtensional : ∀ p q : pendingState, (∀ i : node, pendingAt p i = pendingAt q i) → p = q)
    (h_pendingInitiallyZero : ∀ i : node, pendingAt noPending i = 0)
    (h_pendingEmptyTotal : pendingTotal noPending = 0)
    (h_pendingSetRead : ∀ (p : pendingState) (i j : node) (v : Int),
      pendingAt (setPending p i v) j = if j = i then v else pendingAt p j)
    (h_pendingSetTotal : ∀ (p : pendingState) (i : node) (v : Int),
      pendingTotal (setPending p i v) = pendingTotal p + v - pendingAt p i)
    (p : pendingState) (h_nonneg : ∀ i : node, 0 ≤ pendingAt p i) (j : node) :
    pendingAt p j ≤ pendingTotal p := by
  rw [pendingTotal_eq_sum numNodes indexOf nodeAt noPending pendingAt setPending pendingTotal
    h_index_range h_index_section h_index_retraction h_pendingExtensional
    h_pendingInitiallyZero h_pendingEmptyTotal h_pendingSetRead h_pendingSetTotal p]
  have := sumRange_single_le (fun m => pendingAt p (nodeAt m)) numNodes
    (fun k _ => h_nonneg _) (indexOf j) (h_index_range j)
  simpa [h_index_retraction] using this

theorem pendingAt_eq_zero_of_total_zero {node pendingState : Type} [DecidableEq node]
    (numNodes : Nat) (indexOf : node → Nat) (nodeAt : Nat → node)
    (noPending : pendingState) (pendingAt : pendingState → node → Int)
    (setPending : pendingState → node → Int → pendingState) (pendingTotal : pendingState → Int)
    (h_index_range : ∀ n : node, indexOf n < numNodes)
    (h_index_section : ∀ i : Nat, i < numNodes → indexOf (nodeAt i) = i)
    (h_index_retraction : ∀ n : node, nodeAt (indexOf n) = n)
    (h_pendingExtensional : ∀ p q : pendingState, (∀ i : node, pendingAt p i = pendingAt q i) → p = q)
    (h_pendingInitiallyZero : ∀ i : node, pendingAt noPending i = 0)
    (h_pendingEmptyTotal : pendingTotal noPending = 0)
    (h_pendingSetRead : ∀ (p : pendingState) (i j : node) (v : Int),
      pendingAt (setPending p i v) j = if j = i then v else pendingAt p j)
    (h_pendingSetTotal : ∀ (p : pendingState) (i : node) (v : Int),
      pendingTotal (setPending p i v) = pendingTotal p + v - pendingAt p i)
    (p : pendingState) (h_nonneg : ∀ i : node, 0 ≤ pendingAt p i)
    (h_zero : pendingTotal p = 0) (j : node) :
    pendingAt p j = 0 := by
  have := pendingAt_le_total numNodes indexOf nodeAt noPending pendingAt setPending pendingTotal
    h_index_range h_index_section h_index_retraction h_pendingExtensional
    h_pendingInitiallyZero h_pendingEmptyTotal h_pendingSetRead h_pendingSetTotal p h_nonneg j
  have := h_nonneg j
  omega

theorem pendingTotal_eq_zero_of_all_zero {node pendingState : Type} [DecidableEq node]
    (numNodes : Nat) (indexOf : node → Nat) (nodeAt : Nat → node)
    (noPending : pendingState) (pendingAt : pendingState → node → Int)
    (setPending : pendingState → node → Int → pendingState) (pendingTotal : pendingState → Int)
    (h_index_range : ∀ n : node, indexOf n < numNodes)
    (h_index_section : ∀ i : Nat, i < numNodes → indexOf (nodeAt i) = i)
    (h_index_retraction : ∀ n : node, nodeAt (indexOf n) = n)
    (h_pendingExtensional : ∀ p q : pendingState, (∀ i : node, pendingAt p i = pendingAt q i) → p = q)
    (h_pendingInitiallyZero : ∀ i : node, pendingAt noPending i = 0)
    (h_pendingEmptyTotal : pendingTotal noPending = 0)
    (h_pendingSetRead : ∀ (p : pendingState) (i j : node) (v : Int),
      pendingAt (setPending p i v) j = if j = i then v else pendingAt p j)
    (h_pendingSetTotal : ∀ (p : pendingState) (i : node) (v : Int),
      pendingTotal (setPending p i v) = pendingTotal p + v - pendingAt p i)
    (p : pendingState) (h : ∀ i : node, pendingAt p i = 0) :
    pendingTotal p = 0 := by
  rw [pendingTotal_eq_sum numNodes indexOf nodeAt noPending pendingAt setPending pendingTotal
    h_index_range h_index_section h_index_retraction h_pendingExtensional
    h_pendingInitiallyZero h_pendingEmptyTotal h_pendingSetRead h_pendingSetTotal p]
  simp [h]
end

-- lemma module EwdCondLemmas
section
theorem ewd_enabled_cond {node colorT : Type} (white black : colorT)
    (hwb : white ≠ black) (hcolors : ∀ y : colorT, y = white ∨ y = black)
    (numNodes : Nat) (indexOf : node → Nat) (nodeAt : Nat → node)
    (h_n_positive : numNodes ≥ 1)
    (h_index_range : ∀ n : node, indexOf n < numNodes)
    (h_index_section : ∀ i : Nat, i < numNodes → indexOf (nodeAt i) = i)
    (h_index_retraction : ∀ n : node, nodeAt (indexOf n) = n)
    (active : node → Bool) (color : node → colorT) (counter : node → Int)
    (tokPos : node) (tokQ : Int) (tokColor : colorT) (B : Int)
    (hall : ∀ i, active i = false)
    (hnD : ¬ (tokPos = nodeAt 0 ∧ tokColor = white ∧ tokQ + counter (nodeAt 0) = 0 ∧
        color (nodeAt 0) = white ∧ active (nodeAt 0) = false))
    (hinv : ((∀ I, indexOf tokPos < indexOf I → ¬ active I = true) ∧
          ((List.range (indexOf tokPos + 1)).map (fun m => counter (nodeAt m))).sum + tokQ = B) ∨
        ((List.range (indexOf tokPos + 1)).map (fun m => counter (nodeAt m))).sum + tokQ > 0 ∨
        (∃ I, indexOf I ≤ indexOf tokPos ∧ color I = black) ∨ tokColor = black)
    (hsum : B = ((List.range numNodes).map (fun m => counter (nodeAt m))).sum)
    (hB : B = 0) :
    (tokPos = nodeAt 0 ∧
        (tokColor = black ∨ color (nodeAt 0) = black ∨ counter (nodeAt 0) + tokQ > 0) ∧
        (tokColor ≠ white ∨ color (nodeAt 0) ≠ white ∨ nodeAt (numNodes - 1) ≠ nodeAt 0 ∨ tokQ ≠ 0)) ∨
      (tokPos ≠ nodeAt 0 ∧ active tokPos = false ∧ nodeAt (indexOf tokPos - 1) ≠ tokPos) := by
  by_cases hp : tokPos = nodeAt 0
  · left
    have hk : indexOf tokPos = 0 := by
      rw [hp]; exact h_index_section 0 (by omega)
    have hS : ((List.range (indexOf tokPos + 1)).map (fun m => counter (nodeAt m))).sum
        = counter (nodeAt 0) := by
      rw [hk]; simp
    have hcI : ∀ I, indexOf I ≤ indexOf tokPos → color I = black → color (nodeAt 0) = black := by
      intro I h1 h2
      have : I = nodeAt 0 := by
        calc I = nodeAt (indexOf I) := (h_index_retraction I).symm
          _ = nodeAt 0 := by rw [show indexOf I = 0 by omega]
      rw [← this]; exact h2
    have hnD' : ¬ (tokColor = white ∧ tokQ + counter (nodeAt 0) = 0 ∧ color (nodeAt 0) = white) := by
      intro ⟨a, b, c⟩
      exact hnD ⟨hp, a, b, c, hall _⟩
    have h2 : tokColor = black ∨ color (nodeAt 0) = black ∨ counter (nodeAt 0) + tokQ > 0 := by
      rcases hinv with ⟨_, h⟩ | h | ⟨I, h1, h2⟩ | h
      · rw [hS] at h
        by_contra hc
        push_neg at hc
        obtain ⟨a, b, c⟩ := hc
        apply hnD'
        refine ⟨?_, by omega, ?_⟩
        · rcases hcolors tokColor with h | h
          · exact h
          · exact absurd h a
        · rcases hcolors (color (nodeAt 0)) with h | h
          · exact h
          · exact absurd h b
      · rw [hS] at h; right; right; omega
      · right; left; exact hcI I h1 h2
      · left; exact h
    refine ⟨hp, h2, ?_⟩
    by_contra hc
    push_neg at hc
    obtain ⟨a, b, c, d⟩ := hc
    have hn1 : numNodes = 1 := by
      have := h_index_section (numNodes - 1) (by omega)
      rw [c, h_index_section 0 (by omega)] at this
      omega
    subst hn1
    have hs1 : ((List.range 1).map (fun m => counter (nodeAt m))).sum = counter (nodeAt 0) := by
      simp
    rw [hs1] at hsum
    rcases h2 with h | h | h
    · exact hwb (a.symm.trans h)
    · exact hwb (b.symm.trans h)
    · omega
  · right
    have hk : 1 ≤ indexOf tokPos := by
      by_contra hc
      apply hp
      have : indexOf tokPos = 0 := by omega
      rw [← h_index_retraction tokPos, this]
    refine ⟨hp, hall _, ?_⟩
    intro h
    have := congrArg indexOf h
    rw [h_index_section _ (by have := h_index_range tokPos; omega)] at this
    omega
end

-- Representation: a pending message count is never negative.
-- Needed by RecvMsg on token_inv (B ≥ pending i > 0) and by the temporal proof.
invariant [pending_nonneg] ∀ I, (0 : Int) ≤ pending I

-- Argument (EWD998's P0): the messages in flight equal the sum of the counters.
-- S(k) = Σ_{m<k} counter (nodeAt m) is written as a List.sum over List.range.
invariant [sum_B] B = ((List.range numNodes).map (fun m => counter (nodeAt m))).sum

-- Argument (EWD998's P1 ∨ P2 ∨ P3 ∨ P4), with S(pos+1) the counters at index ≤ pos:
--   P1: every node beyond the token is passive and S(pos+1) + q = B
--       (i.e. q is the sum of the counters beyond the token);
--   P2: S(pos+1) + q > 0;  P3: a node at or before the token is black;  P4: the token is black.
invariant [token_inv]
  ((∀ I, indexOf tokPos < indexOf I → ¬ active I) ∧
     ((List.range (indexOf tokPos + 1)).map (fun m => counter (nodeAt m))).sum + tokQ = B) ∨
  ((List.range (indexOf tokPos + 1)).map (fun m => counter (nodeAt m))).sum + tokQ > (0 : Int) ∨
  (∃ I, indexOf I ≤ indexOf tokPos ∧ color I = black) ∨
  tokColor = black

-- The safety property follows from token_inv in one state: at detection P2, P3, P4 fail
-- (the only node at index ≤ 0 is nodeAt 0), so P1 gives all passive and B = counter 0 + q = 0.
derive [TerminationDetection] from [token_inv]

-- Helpers for the temporal proof TDRefinement (detected → terminated, in the form the
-- refinement's step and liveness parts read).
-- At detection every node is passive and nothing is in flight: TerminationDetection gives
-- B = 0, and with pending_nonneg each entry of a zero total is 0.
invariant [detected_terminated]
  (tokPos = nodeAt 0 ∧ tokColor = white ∧ tokQ + counter (nodeAt 0) = (0 : Int) ∧
     color (nodeAt 0) = white ∧ ¬ active (nodeAt 0)) →
    ∀ I, ¬ active I ∧ pending I = (0 : Int)
derive [detected_terminated] from [TerminationDetection, pending_nonneg]

-- With nothing in flight the total B is 0 (pending-total laws: pendingTotal = Σ pendingAt).
invariant [quiet_B_zero] (∀ I, pending I = (0 : Int)) → B = (0 : Int)
derive [quiet_B_zero] from []
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- lemma module EwdTemporal
section
/-- Token-side sum S(pos+1) + q: counters at index ≤ pos plus the token's count. -/
def ewdX {node : Type} (indexOf : node → Nat) (nodeAt : Nat → node)
    (counter : node → Int) (tokPos : node) (tokQ : Int) : Int :=
  ((List.range (indexOf tokPos + 1)).map (fun m => counter (nodeAt m))).sum + tokQ

/-- Stage (k, p) of the token after termination: p is the token's index;
    k = 0: token white, every node white, X = 0;
    k = 1: X = 0, nodes beyond the token white, node 0 white;
    k = 2: no further condition. -/
def ewdStage {node colorT : Type} (white : colorT) (indexOf : node → Nat) (nodeAt : Nat → node)
    (color : node → colorT) (counter : node → Int) (tokPos : node) (tokQ : Int) (tokColor : colorT)
    (c : Nat × Nat) : Prop :=
  indexOf tokPos = c.2 ∧ c.1 ≤ 2 ∧
  (c.1 = 0 → tokColor = white ∧ (∀ j, color j = white) ∧
      ewdX indexOf nodeAt counter tokPos tokQ = 0) ∧
  (c.1 = 1 → ewdX indexOf nodeAt counter tokPos tokQ = 0 ∧
      (∀ j, indexOf tokPos < indexOf j → color j = white) ∧ color (nodeAt 0) = white)

theorem always_and_later {σ : Type} {p : Lentil.pred σ} : (□ p) |-tl- (□ (p ∧ ◯ p)) := by
  tunfold_simp
  intro e i h k
  exact ⟨h k, by simpa [Nat.add_assoc] using h (k + 1)⟩
end

-- lemma module EwdStageLemmas
section
theorem ewd_pt_stage {node colorT : Type} (white black : colorT) (hwb : white ≠ black)
    (numNodes : Nat) (indexOf : node → Nat) (nodeAt : Nat → node)
    (h_index_range : ∀ n : node, indexOf n < numNodes)
    (h_index_section : ∀ i : Nat, i < numNodes → indexOf (nodeAt i) = i)
    (h_index_retraction : ∀ n : node, nodeAt (indexOf n) = n)
    (color color' : node → colorT) (counter : node → Int)
    (tokPos tokPos' : node) (tokQ tokQ' : Int) (tokColor tokColor' : colorT)
    (hx0 : tokPos ≠ nodeAt 0)
    (hcx : color' tokPos = white) (hco : ∀ y, y ≠ tokPos → color' y = color y)
    (htp : tokPos' = nodeAt (indexOf tokPos - 1)) (htq : tokQ' = tokQ + counter tokPos)
    (htc : color tokPos ≠ black → tokColor' = tokColor)
    (c : Nat × Nat) (hc : ewdStage white indexOf nodeAt color counter tokPos tokQ tokColor c) :
    Prod.Lex (· < ·) (· < ·) (c.1, c.2 - 1) c ∧
      ewdStage white indexOf nodeAt color' counter tokPos' tokQ' tokColor' (c.1, c.2 - 1) := by
  obtain ⟨c1, c2⟩ := c
  obtain ⟨h1, h2, h3, h4⟩ := hc
  simp only at h1 h2 h3 h4
  have hk0 : indexOf tokPos ≠ 0 := by
    intro h
    apply hx0
    rw [← h_index_retraction tokPos, h]
  have hkr := h_index_range tokPos
  have hidx' : indexOf tokPos' = indexOf tokPos - 1 := by
    rw [htp]; exact h_index_section _ (by omega)
  have hX : ewdX indexOf nodeAt counter tokPos' tokQ' = ewdX indexOf nodeAt counter tokPos tokQ := by
    unfold ewdX
    rw [hidx', show indexOf tokPos - 1 + 1 = indexOf tokPos by omega, htq,
      sumRange_succ (fun m => counter (nodeAt m)) (indexOf tokPos)]
    simp only [h_index_retraction]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : c2 - 1 < c2 := by omega
    exact Prod.Lex.right _ this
  · simp only; rw [hidx', h1]
  · simpa using h2
  · intro h0
    simp only at h0
    obtain ⟨ht, hall, hx⟩ := h3 h0
    refine ⟨?_, ?_, ?_⟩
    · rw [htc (by rw [hall tokPos]; exact hwb), ht]
    · intro j
      by_cases hj : j = tokPos
      · subst hj; exact hcx
      · rw [hco j hj, hall j]
    · rw [hX]; exact hx
  · intro h0
    simp only at h0
    obtain ⟨hx, hbeyond, hn0⟩ := h4 h0
    refine ⟨by rw [hX]; exact hx, ?_, ?_⟩
    · intro j hj
      rw [hidx'] at hj
      by_cases hjt : j = tokPos
      · subst hjt; exact hcx
      · rw [hco j hjt]
        apply hbeyond
        have : indexOf j ≠ indexOf tokPos := by
          intro h
          apply hjt
          rw [← h_index_retraction j, h, h_index_retraction]
        omega
    · rw [hco _ (fun h => hx0 h.symm)]; exact hn0

theorem ewd_ip_stage {node colorT : Type} (white black : colorT) (hwb : white ≠ black)
    (hcolors : ∀ y : colorT, y = white ∨ y = black)
    (numNodes : Nat) (indexOf : node → Nat) (nodeAt : Nat → node)
    (h_n_positive : numNodes ≥ 1)
    (h_index_range : ∀ n : node, indexOf n < numNodes)
    (h_index_section : ∀ i : Nat, i < numNodes → indexOf (nodeAt i) = i)
    (h_index_retraction : ∀ n : node, nodeAt (indexOf n) = n)
    (color color' : node → colorT) (counter : node → Int)
    (tokPos tokPos' : node) (tokQ tokQ' : Int) (tokColor tokColor' : colorT)
    (hsum : ((List.range numNodes).map (fun m => counter (nodeAt m))).sum = 0)
    (hp : tokPos = nodeAt 0)
    (hnd : ¬ (tokColor = white ∧ tokQ + counter (nodeAt 0) = 0 ∧ color (nodeAt 0) = white))
    (hc0 : color' (nodeAt 0) = white) (hco : ∀ y, y ≠ nodeAt 0 → color' y = color y)
    (htp : tokPos' = nodeAt (numNodes - 1)) (htq : tokQ' = 0) (htc : tokColor' = white)
    (c : Nat × Nat) (hc : ewdStage white indexOf nodeAt color counter tokPos tokQ tokColor c) :
    ∃ d : Nat × Nat, Prod.Lex (· < ·) (· < ·) d c ∧
      ewdStage white indexOf nodeAt color' counter tokPos' tokQ' tokColor' d := by
  obtain ⟨c1, c2⟩ := c
  obtain ⟨h1, h2, h3, h4⟩ := hc
  simp only at h1 h2 h3 h4
  have hi0 : indexOf tokPos = 0 := by rw [hp]; exact h_index_section 0 (by omega)
  have hidx' : indexOf tokPos' = numNodes - 1 := by
    rw [htp]; exact h_index_section _ (by omega)
  have hX : ewdX indexOf nodeAt counter tokPos' tokQ' = 0 := by
    unfold ewdX
    rw [hidx', show numNodes - 1 + 1 = numNodes by omega, htq, hsum]
    rfl
  have hX0 : ewdX indexOf nodeAt counter tokPos tokQ = tokQ + counter (nodeAt 0) := by
    unfold ewdX
    rw [hi0, sumRange_succ]
    simp
    omega
  have hc2 : c2 = 0 := by omega
  have hb : ∀ j, numNodes - 1 < indexOf j → False := fun j hj => by
    have := h_index_range j; omega
  have hcase : c1 = 0 ∨ c1 = 1 ∨ c1 = 2 := by omega
  rcases hcase with h | h | h
  · exfalso
    obtain ⟨ht, hall, hx⟩ := h3 h
    exact hnd ⟨ht, by rw [← hX0]; exact hx, hall _⟩
  · subst h
    obtain ⟨hx, hbeyond, hn0⟩ := h4 rfl
    refine ⟨(0, numNodes - 1), Prod.Lex.left _ _ (by omega), hidx', by omega, ?_, ?_⟩
    · intro _
      refine ⟨htc, ?_, hX⟩
      intro j
      by_cases hj : j = nodeAt 0
      · subst hj; exact hc0
      · rw [hco j hj]
        apply hbeyond
        have : indexOf j ≠ 0 := by
          intro h
          apply hj
          rw [← h_index_retraction j, h]
        omega
    · intro h; omega
  · subst h
    refine ⟨(1, numNodes - 1), Prod.Lex.left _ _ (by omega), hidx', by omega, ?_, ?_⟩
    · intro h; omega
    · intro _
      exact ⟨hX, fun j hj => (hb j (by rw [← hidx']; exact hj)).elim, hc0⟩
end

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem initializer_token_inv (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (pendingState : Type) [pendingState_dec_eq : DecidableEq.{1} pendingState]
    [pendingState_inhabited : Inhabited.{1} pendingState] (colorT : Type) [colorT_dec_eq : DecidableEq.{1} colorT]
    [colorT_inhabited : Inhabited.{1} colorT] [colorT_Enum : @colorT_EnumClass colorT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node pendingState colorT __veil_f)
          (State.Label.toCodomain node pendingState colorT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node pendingState colorT __veil_f)
          (State.Label.toCodomain node pendingState colorT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node pendingState colorT) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited
        colorT colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum ρ_sub)
      (fun _ _ => True)
      (@token_inv ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named

@[veil]
theorem InitiateProbe_token_inv (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (pendingState : Type) [pendingState_dec_eq : DecidableEq.{1} pendingState]
    [pendingState_inhabited : Inhabited.{1} pendingState] (colorT : Type) [colorT_dec_eq : DecidableEq.{1} colorT]
    [colorT_inhabited : Inhabited.{1} colorT] [colorT_Enum : @colorT_EnumClass colorT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node pendingState colorT __veil_f)
          (State.Label.toCodomain node pendingState colorT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node pendingState colorT __veil_f)
          (State.Label.toCodomain node pendingState colorT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node pendingState colorT) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@InitiateProbe.ext ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited
        colorT colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum ρ_sub)
      (@Invariants ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@token_inv ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [sum_B, token_inv] (assumptions := [n_positive, index_range, index_section])
  intro _ _
  have hs := h_index_section (th.numNodes - 1) (by omega)
  rw [hs]
  have hn : th.numNodes - 1 + 1 = th.numNodes := by omega
  rw [hn]
  left
  refine ⟨?_, h_sum_B.symm⟩
  intro I hI
  have := h_index_range I
  omega

@[veil]
theorem Deactivate_token_inv (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (pendingState : Type) [pendingState_dec_eq : DecidableEq.{1} pendingState]
    [pendingState_inhabited : Inhabited.{1} pendingState] (colorT : Type) [colorT_dec_eq : DecidableEq.{1} colorT]
    [colorT_inhabited : Inhabited.{1} colorT] [colorT_Enum : @colorT_EnumClass colorT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node pendingState colorT __veil_f)
          (State.Label.toCodomain node pendingState colorT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node pendingState colorT __veil_f)
          (State.Label.toCodomain node pendingState colorT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node pendingState colorT) ρ]
    [Deactivate_dec_0 :
      veil_delta% @Ewd998EWD998.Deactivate._veil_dec_type_0 χ node pendingState colorT χ_rep] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@Deactivate.ext ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited
        colorT colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub Deactivate_dec_0)
      (@Assumptions ρ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum ρ_sub)
      (@Invariants ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@token_inv ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [token_inv]
  intro x _ i _
  rcases h_token_inv with ⟨h1, h2⟩ | h | h | h
  · left
    exact ⟨fun I hI _ => h1 I hI, h2⟩
  · right; left; exact h
  · right; right; left; exact h
  · right; right; right; exact h

@[veil]
theorem TerminationDetection_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (pendingState : Type) [pendingState_dec_eq : DecidableEq.{1} pendingState]
    [pendingState_inhabited : Inhabited.{1} pendingState] (colorT : Type) [colorT_dec_eq : DecidableEq.{1} colorT]
    [colorT_inhabited : Inhabited.{1} colorT] [colorT_Enum : @colorT_EnumClass colorT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node pendingState colorT __veil_f)
          (State.Label.toCodomain node pendingState colorT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node pendingState colorT __veil_f)
          (State.Label.toCodomain node pendingState colorT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node pendingState colorT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
          colorT_dec_eq colorT_inhabited colorT_Enum ρ_sub th) →
        (@token_inv ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
            colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@TerminationDetection ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq
            pendingState_inhabited colorT colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) := by
  unveil_named [token_inv] (assumptions := [n_positive, index_section, index_retraction])
  intro hp hc hq hcol hact
  have h0 := h_index_section 0 (by omega)
  rw [hp, h0] at h_token_inv
  simp only [List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.zero_add] at h_token_inv
  rcases h_token_inv with ⟨h1, h2⟩ | h | ⟨I, hI, hIc⟩ | h
  · refine ⟨?_, ?_⟩
    · intro i
      by_cases hi : i = th.nodeAt 0
      · rw [hi]; exact hact
      · apply h1
        by_contra hlt
        apply hi
        have : th.indexOf i = 0 := by omega
        have := h_index_retraction i
        rw [‹th.indexOf i = 0›] at this
        exact this.symm
    · omega
  · omega
  · have hI0 : th.indexOf I = 0 := by omega
    have := h_index_retraction I
    rw [hI0] at this
    rw [← this] at hIc
    rw [hIc] at hcol
    grind
  · rw [hc] at h
    grind

@[veil]
theorem PassToken_token_inv (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (pendingState : Type) [pendingState_dec_eq : DecidableEq.{1} pendingState]
    [pendingState_inhabited : Inhabited.{1} pendingState] (colorT : Type) [colorT_dec_eq : DecidableEq.{1} colorT]
    [colorT_inhabited : Inhabited.{1} colorT] [colorT_Enum : @colorT_EnumClass colorT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node pendingState colorT __veil_f)
          (State.Label.toCodomain node pendingState colorT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node pendingState colorT __veil_f)
          (State.Label.toCodomain node pendingState colorT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node pendingState colorT) ρ]
    [PassToken_dec_0 : veil_delta% @Ewd998EWD998.PassToken._veil_dec_type_0 node pendingState colorT χ χ_rep] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@PassToken.ext ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub PassToken_dec_0)
      (@Assumptions ρ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum ρ_sub)
      (@Invariants ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@token_inv ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [token_inv] (assumptions := [index_range, index_section, index_retraction])
  intro _ _ i hi0 hia hpos
  subst hpos
  have hk : 1 ≤ th.indexOf st.tokPos := by
    by_contra hc
    have h0 : th.indexOf st.tokPos = 0 := by omega
    apply hi0
    rw [← h_index_retraction st.tokPos, h0]
  have hsec : th.indexOf (th.nodeAt (th.indexOf st.tokPos - 1)) = th.indexOf st.tokPos - 1 :=
    h_index_section _ (by have := h_index_range st.tokPos; omega)
  have hsum : ((List.range (th.indexOf st.tokPos)).map (fun m => st.counter (th.nodeAt m))).sum + st.counter st.tokPos
      = ((List.range (th.indexOf st.tokPos + 1)).map (fun m => st.counter (th.nodeAt m))).sum := by
    rw [List.range_succ, List.map_append, List.sum_append]
    simp [h_index_retraction]
  have hk' : th.indexOf st.tokPos - 1 + 1 = th.indexOf st.tokPos := by omega
  rw [hsec, hk']
  rcases h_token_inv with ⟨hA, hB⟩ | h2 | ⟨I, hI, hc⟩ | h4
  · left
    refine ⟨?_, by omega⟩
    intro I hI
    by_cases he : th.indexOf I = th.indexOf st.tokPos
    · have : I = st.tokPos := by
        rw [← h_index_retraction I, he, h_index_retraction]
      rw [this]; exact hia
    · exact hA I (by omega)
  · right; left; omega
  · by_cases hIi : I = st.tokPos
    · subst hIi
      right; right; right
      intro h; exact absurd hc h
    · right; right; left
      have hne : th.indexOf I ≠ th.indexOf st.tokPos := by
        intro he
        apply hIi
        rw [← h_index_retraction I, he, h_index_retraction]
      refine ⟨I, by omega, ?_⟩
      rw [if_neg (Ne.symm hIi)]; exact hc
  · right; right; right
    intro _; exact h4

@[veil]
theorem initializer_sum_B (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (pendingState : Type) [pendingState_dec_eq : DecidableEq.{1} pendingState]
    [pendingState_inhabited : Inhabited.{1} pendingState] (colorT : Type) [colorT_dec_eq : DecidableEq.{1} colorT]
    [colorT_inhabited : Inhabited.{1} colorT] [colorT_Enum : @colorT_EnumClass colorT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node pendingState colorT __veil_f)
          (State.Label.toCodomain node pendingState colorT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node pendingState colorT __veil_f)
          (State.Label.toCodomain node pendingState colorT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node pendingState colorT) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited
        colorT colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum ρ_sub)
      (fun _ _ => True)
      (@sum_B ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named (assumptions := [pendingEmptyTotal])
  exact h_pendingEmptyTotal

@[veil]
theorem SendMsg_sum_B (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (pendingState : Type) [pendingState_dec_eq : DecidableEq.{1} pendingState]
    [pendingState_inhabited : Inhabited.{1} pendingState] (colorT : Type) [colorT_dec_eq : DecidableEq.{1} colorT]
    [colorT_inhabited : Inhabited.{1} colorT] [colorT_Enum : @colorT_EnumClass colorT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node pendingState colorT __veil_f)
          (State.Label.toCodomain node pendingState colorT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node pendingState colorT __veil_f)
          (State.Label.toCodomain node pendingState colorT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node pendingState colorT) ρ]
    [SendMsg_dec_0 : veil_delta% @Ewd998EWD998.SendMsg._veil_dec_type_0 χ node pendingState colorT χ_rep]
    [SendMsg_dec_1 : veil_delta% @Ewd998EWD998.SendMsg._veil_dec_type_1 χ node pendingState colorT χ_rep] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@SendMsg.ext ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub SendMsg_dec_0 SendMsg_dec_1)
      (@Assumptions ρ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum ρ_sub)
      (@Invariants ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@sum_B ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [sum_B] (assumptions := [index_range, index_section, index_retraction, pendingSetTotal])
  intro x _ x1 _ i _ x2 _ j _
  rw [h_pendingSetTotal, h_sum_B, sumRange_point_update th.numNodes th.indexOf th.nodeAt h_index_section h_index_retraction st.counter i (st.counter i + 1) th.numNodes (le_refl _), if_pos (h_index_range i)]
  omega

@[veil]
theorem SendMsg_token_inv (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (pendingState : Type) [pendingState_dec_eq : DecidableEq.{1} pendingState]
    [pendingState_inhabited : Inhabited.{1} pendingState] (colorT : Type) [colorT_dec_eq : DecidableEq.{1} colorT]
    [colorT_inhabited : Inhabited.{1} colorT] [colorT_Enum : @colorT_EnumClass colorT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node pendingState colorT __veil_f)
          (State.Label.toCodomain node pendingState colorT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node pendingState colorT __veil_f)
          (State.Label.toCodomain node pendingState colorT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node pendingState colorT) ρ]
    [SendMsg_dec_0 : veil_delta% @Ewd998EWD998.SendMsg._veil_dec_type_0 χ node pendingState colorT χ_rep]
    [SendMsg_dec_1 : veil_delta% @Ewd998EWD998.SendMsg._veil_dec_type_1 χ node pendingState colorT χ_rep] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@SendMsg.ext ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub SendMsg_dec_0 SendMsg_dec_1)
      (@Assumptions ρ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum ρ_sub)
      (@Invariants ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@token_inv ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [token_inv] (assumptions := [index_range, index_section, index_retraction, pendingSetTotal])
  have key : ∀ (c : node → Int) (i : node) (v : Int) (n : Nat), n ≤ th.numNodes →
      ((List.range n).map (fun m => if i = th.nodeAt m then v else c (th.nodeAt m))).sum
        = ((List.range n).map (fun m => c (th.nodeAt m))).sum + (if th.indexOf i < n then v - c i else 0) := by
    intro c i v n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append, ih']
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      by_cases hi : i = th.nodeAt n
      · have h1 : th.indexOf i = n := by rw [hi]; exact h_index_section n (by omega)
        rw [if_pos hi]
        have h2 : c i = c (th.nodeAt n) := by rw [← hi]
        split_ifs <;> omega
      · have h1 : th.indexOf i ≠ n := by
          intro h; apply hi; rw [← h, h_index_retraction]
        rw [if_neg hi]
        split_ifs <;> omega
  intro x hx x1 hx1 i hia x2 hx2 j hj
  have hn : th.indexOf st.tokPos + 1 ≤ th.numNodes := by have := h_index_range st.tokPos; omega
  rw [key st.counter i (st.counter i + 1) _ hn, h_pendingSetTotal]
  rcases h_token_inv with ⟨hA, hB⟩ | h2 | h3 | h4
  · left
    have hle : th.indexOf i < th.indexOf st.tokPos + 1 := by
      by_contra hc
      have := hA i (by omega)
      rw [hia] at this
      exact absurd this (by simp)
    rw [if_pos hle]
    exact ⟨hA, by omega⟩
  · right; left
    split_ifs <;> omega
  · right; right; left; exact h3
  · right; right; right; exact h4

@[veil]
theorem RecvMsg_sum_B (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (pendingState : Type) [pendingState_dec_eq : DecidableEq.{1} pendingState]
    [pendingState_inhabited : Inhabited.{1} pendingState] (colorT : Type) [colorT_dec_eq : DecidableEq.{1} colorT]
    [colorT_inhabited : Inhabited.{1} colorT] [colorT_Enum : @colorT_EnumClass colorT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node pendingState colorT __veil_f)
          (State.Label.toCodomain node pendingState colorT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node pendingState colorT __veil_f)
          (State.Label.toCodomain node pendingState colorT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node pendingState colorT) ρ]
    [RecvMsg_dec_0 :
      veil_delta%
        @Ewd998EWD998.RecvMsg._veil_dec_type_0 node pendingState colorT χ node_dec_eq node_inhabited
          pendingState_dec_eq pendingState_inhabited colorT_dec_eq colorT_inhabited colorT_Enum χ_rep χ_rep_lawful] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@RecvMsg.ext ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub RecvMsg_dec_0)
      (@Assumptions ρ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum ρ_sub)
      (@Invariants ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@sum_B ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [sum_B] (assumptions := [index_range, index_section, index_retraction, pendingSetTotal])
  intro x _ i _
  rw [h_pendingSetTotal, h_sum_B, sumRange_point_update th.numNodes th.indexOf th.nodeAt h_index_section h_index_retraction st.counter i (st.counter i - 1) th.numNodes (le_refl _), if_pos (h_index_range i)]
  omega

@[veil]
theorem RecvMsg_token_inv (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (pendingState : Type) [pendingState_dec_eq : DecidableEq.{1} pendingState]
    [pendingState_inhabited : Inhabited.{1} pendingState] (colorT : Type) [colorT_dec_eq : DecidableEq.{1} colorT]
    [colorT_inhabited : Inhabited.{1} colorT] [colorT_Enum : @colorT_EnumClass colorT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node pendingState colorT __veil_f)
          (State.Label.toCodomain node pendingState colorT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node pendingState colorT __veil_f)
          (State.Label.toCodomain node pendingState colorT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node pendingState colorT) ρ]
    [RecvMsg_dec_0 :
      veil_delta%
        @Ewd998EWD998.RecvMsg._veil_dec_type_0 node pendingState colorT χ node_dec_eq node_inhabited
          pendingState_dec_eq pendingState_inhabited colorT_dec_eq colorT_inhabited colorT_Enum χ_rep χ_rep_lawful] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@RecvMsg.ext ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub RecvMsg_dec_0)
      (@Assumptions ρ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum ρ_sub)
      (@Invariants ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@token_inv ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
        colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [token_inv, pending_nonneg] (assumptions := [index_range, index_section, index_retraction, pendingExtensional, pendingInitiallyZero, pendingEmptyTotal, pendingSetRead, pendingSetTotal])
  intro x hx i hi
  have hn : th.indexOf st.tokPos + 1 ≤ th.numNodes := by have := h_index_range st.tokPos; omega
  have hle_tot := @pendingAt_le_total _ _ (fun a b => Classical.propDecidable (a = b)) th.numNodes th.indexOf th.nodeAt th.noPending th.pendingAt th.setPending th.pendingTotal
    h_index_range h_index_section h_index_retraction h_pendingExtensional
    h_pendingInitiallyZero h_pendingEmptyTotal h_pendingSetRead h_pendingSetTotal st.payloads h_pending_nonneg i
  rw [@sumRange_point_update _ node_dec_eq th.numNodes th.indexOf th.nodeAt h_index_section h_index_retraction st.counter i (st.counter i - 1) _ hn, h_pendingSetTotal]
  by_cases hle : th.indexOf i < th.indexOf st.tokPos + 1
  · right; right; left
    exact ⟨i, by omega, fun h => absurd rfl h⟩
  · rw [if_neg hle]
    rcases h_token_inv with ⟨hA, hB⟩ | h2 | ⟨I, hI, hc⟩ | h4
    · right; left; omega
    · right; left; omega
    · right; right; left; exact ⟨I, hI, fun _ => hc⟩
    · right; right; right; exact h4

@[veil]
theorem detected_terminated_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (pendingState : Type) [pendingState_dec_eq : DecidableEq.{1} pendingState]
    [pendingState_inhabited : Inhabited.{1} pendingState] (colorT : Type) [colorT_dec_eq : DecidableEq.{1} colorT]
    [colorT_inhabited : Inhabited.{1} colorT] [colorT_Enum : @colorT_EnumClass colorT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node pendingState colorT __veil_f)
          (State.Label.toCodomain node pendingState colorT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node pendingState colorT __veil_f)
          (State.Label.toCodomain node pendingState colorT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node pendingState colorT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited colorT
          colorT_dec_eq colorT_inhabited colorT_Enum ρ_sub th) →
        (@TerminationDetection ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq
            pendingState_inhabited colorT colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) →
          (@pending_nonneg ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq pendingState_inhabited
              colorT colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@detected_terminated ρ σ node node_dec_eq node_inhabited pendingState pendingState_dec_eq
              pendingState_inhabited colorT colorT_dec_eq colorT_inhabited colorT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub
              th st) := by
  unveil_named [TerminationDetection, pending_nonneg]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := has
  intro a b c d e I
  obtain ⟨hA, hT⟩ := h_TerminationDetection a b c d e
  refine ⟨hA I, ?_⟩
  exact @pendingAt_eq_zero_of_total_zero _ _ (fun a b => Classical.propDecidable (a = b)) th.numNodes th.indexOf th.nodeAt th.noPending th.pendingAt th.setPending th.pendingTotal h2 h3 h4 h5 h6 h7 h8 h9 st.payloads h_pending_nonneg hT I
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/ewd998/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end Ewd998EWD998
