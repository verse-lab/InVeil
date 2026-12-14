import VeilRefinement.Frontend

/-! Translation of `SyncTerminationDetection.tla`. -/
veil module Ewd840SyncTerminationDetectionConcrete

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end Ewd840SyncTerminationDetectionConcrete
