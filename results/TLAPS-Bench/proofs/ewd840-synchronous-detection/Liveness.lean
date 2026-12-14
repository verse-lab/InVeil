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

/-! Translation of `SyncTerminationDetection.tla`. -/
veil module Ewd840SyncTerminationDetection

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
type node

immutable individual numNodes : Nat
immutable function indexOf : node → Nat
immutable function nodeAt : Nat → node
relation active : node → Bool
individual terminationDetected : Bool

#gen_state

assumption [n_positive] numNodes ≥ 1
assumption [index_range] ∀ n : node, indexOf n < numNodes
assumption [index_section] ∀ i : Nat, i < numNodes → indexOf (nodeAt i) = i
assumption [index_retraction] ∀ n : node, nodeAt (indexOf n) = n

ghost relation terminated :=
  ∀ i : node, ¬ active i

after_init {
  active I := *
  if terminated then
    terminationDetected := *
  else
    terminationDetected := false
}

action Terminate (i : node) {
  require active i
  active i := false
  let chooseNew ← pick Bool
  if chooseNew then
    if terminated then
      terminationDetected := true
    else
      terminationDetected := false
}

action Wakeup (i j : node) {
  require active i
  active j := true
}

action DetectTermination {
  require terminated
  terminationDetected := true
}

action stutter { pure () }

-- Each goal assumes Spec's weak fairness for state-changing detections.
temporal [TDCorrect]
  𝒲ℱ (⌜ ¬ terminationDetected ⌝ ∧ DetectTermination) →
  ⌜ terminationDetected → terminated ⌝

temporal [Quiescence]
  𝒲ℱ (⌜ ¬ terminationDetected ⌝ ∧ DetectTermination) →
  □ (⌜ terminated ⌝ → □ ⌜ terminated ⌝)

temporal [Liveness]
  𝒲ℱ (⌜ ¬ terminationDetected ⌝ ∧ DetectTermination) →
  (⌜ terminated ⌝ ↝ ⌜ terminationDetected ⌝)

-- The model declares no safety clause; its obligations are temporal (TDCorrect,
-- Quiescence, Liveness). The baseline keeps one cheap inductive clause.
--
-- Argument: terminationDetected is set to true only when every node is passive
-- (DetectTermination's guard, or Terminate's `if terminated` branch, or init's
-- `if terminated` branch), and Terminate/Wakeup, the only actions that could
-- make a node active again, are disabled once every node is passive.
invariant [td_implies_terminated] terminationDetected → ∀ i, ¬ active i
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- Establish the invariant used in the temporal proof for every reachable state.
#shrink_vc_premises "results/TLAPS-Bench/proofs/ewd840-synchronous-detection/Premises.json"
#inveil_gen_theorems (certificate := HeadCorrect)

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [TDCorrect]
  set_option veil.temporal.moduleAtoms true in
    tintro hFair
    tclear * - hInit
    unveil_temporal
    grind

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [Quiescence]
  set_option veil.temporal.moduleAtoms true in
    tintro hFair
    -- Once every node is passive, no step can wake one: Terminate and Wakeup need an active node
    thave hStable : □ (⌜ terminated ⌝ → ◯ ⌜ terminated ⌝) by
      tclear * - hNext
      tmonotone
      unveil_temporal
      grind
    tclear * - hStable
    ttoggle_goal_under_always
    tintro hT
    trewrite [Lentil.always_induction]
    tsplit_ands
    · tassumption
    · tassumption

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [Liveness]
  set_option veil.temporal.moduleAtoms true in
    tintro hFair
    tclear hInit hInv
    -- Split a terminated state on whether termination is already detected
    thave hSplit : ⌜ terminated ⌝ ⇒ (⌜ terminated ∧ terminationDetected ⌝ ∨ ⌜ terminated ∧ ¬ terminationDetected ⌝) by
      tclear * -
      tmonotone
      unveil_temporal
      grind
    -- Already detected
    thave hDone : ⌜ terminated ∧ terminationDetected ⌝ ↝ ⌜ terminationDetected ⌝ by
      tclear * -
      tapply Lentil.leads_to_of_always_implies
      tmonotone
      unveil_temporal
      grind
    -- Not yet detected: WF1 with the fair action ¬td ∧ DetectTermination
    thave hWF : ⌜ terminated ∧ ¬ terminationDetected ⌝ ↝ ⌜ terminationDetected ⌝ by
      tclear * - hNext hFair
      trevert hNext hFair
      tapply Lentil.wf1_original'
      tsplit_ands
      all_goals tmonotone
      all_goals unveil_temporal
      all_goals grind
    tapply Lentil.leads_to_conseq_lhs hSplit
    tapply Lentil.leads_to_or_lhs' hDone hWF

end Ewd840SyncTerminationDetection
