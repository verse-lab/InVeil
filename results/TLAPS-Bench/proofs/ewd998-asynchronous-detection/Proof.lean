import VeilRefinement.Frontend

/-!
# Detecting termination under weak fairness

Once the system has terminated, the detector eventually reports termination.
The proof separates the cases where detection has already happened and where
the detector still needs to run.
-/

/-! Translation of `AsyncTerminationDetection_proof/AsyncTerminationDetection.tla`
    (re-exported by `AsyncTerminationDetection_proofDefs.tla`) and its `Safe`
    property, asserted as theorem `Safety == Init /\ [][Next]_vars => []Safe`
    in `AsyncTerminationDetection_proof.tla`.

    The carrier is bijective to the source interval `0..N-1`.
    Pending counts remain natural numbers in every configuration. -/
veil module Ewd998AsyncTerminationDetection

type node

-- CONSTANT N; ASSUME N \in Nat \ {0}
immutable individual numNodes : Nat
immutable function indexOf : node → Nat
immutable function nodeAt : Nat → node

relation active : node → Bool
function pending : node → Nat
individual terminationDetected : Bool
relation prev_active : node → Bool
function prev_pending : node → Nat

#gen_state

assumption [n_positive] numNodes ≥ 1
assumption [index_range] ∀ n : node, indexOf n < numNodes
assumption [index_section] ∀ i : Nat, i < numNodes → indexOf (nodeAt i) = i
assumption [index_retraction] ∀ n : node, nodeAt (indexOf n) = n

-- terminated == \A n \in Node : ~ active[n] /\ pending[n] = 0
ghost relation terminated :=
  ∀ n : node, ¬ active n ∧ pending n = 0

-- Init: active \in [Node -> BOOLEAN], pending = [n \in Node |-> 0],
--       terminationDetected \in {FALSE, terminated}
after_init {
  active I := *
  pending I := 0
  if terminated then
    terminationDetected := *
  else
    terminationDetected := false
  prev_active I := active I
  prev_pending I := pending I
}

-- `\E i \in Node : Terminate(i)`. `terminationDetected' \in
-- {terminationDetected, terminated'}` is evaluated after the `active`
-- update: when `terminated'` holds the new value is `td \/ b`, otherwise
-- `td /\ b`, for a free choice `b`.
action Terminate {
  prev_active I := active I
  prev_pending I := pending I
  require ∃ i : node, active i
  let i :| active i
  active i := false
  let b ← pick Bool
  if terminated then
    terminationDetected := terminationDetected || b
  else
    terminationDetected := terminationDetected && b
}

-- `\E i,j \in Node : SendMsg(i,j)` (`i = j` allowed, as upstream).
action SendMsg {
  prev_active I := active I
  prev_pending I := pending I
  require ∃ i : node, active i
  let j ← pick node
  pending j := pending j + 1
}

-- `\E i \in Node : RcvMsg(i)`
action RcvMsg {
  prev_active I := active I
  prev_pending I := pending I
  require ∃ i : node, pending i > 0
  let i :| pending i > 0
  active i := true
  pending i := pending i - 1
}

action DetectTermination {
  prev_active I := active I
  prev_pending I := pending I
  require terminated
  terminationDetected := true
}

-- Safe == terminationDetected => terminated
safety [Safe]
  terminationDetected → terminated

-- The source's bracketed Next allows stuttering in every state.
action stutter {
  prev_active I := active I
  prev_pending I := pending I
  pure ()
}

safety [Quiescence]
  (∀ n : node, ¬ prev_active n ∧ prev_pending n = 0) → terminated

-- WF_vars excludes DetectTermination when it leaves the state unchanged.
temporal [Live]
  𝒲ℱ (⌜ ¬ terminationDetected ⌝ ∧ DetectTermination) →
  (⌜ terminated ⌝ ↝ ⌜ terminationDetected ⌝)

#gen_spec

/-! ## Liveness under weak fairness -/

set_option veil.smt.trust false in
prove_temporal_by [Live]
  set_option veil.temporal.moduleAtoms true in
    tclear hInit hInv
    tintro hFair
    -- WF1: from terminated ∧ ¬ td no action re-activates a node or adds a
    -- message, td only rises, and the fair action is enabled and sets td
    thave hWF : ⌜ terminated ∧ ¬ terminationDetected ⌝ ↝ ⌜ terminationDetected ⌝ by
      tclear * - hNext hFair
      trevert hNext hFair
      tapply Lentil.wf1_original'
      tsplit_ands
      all_goals tmonotone
      all_goals unveil_temporal
      all_goals grind
    -- already detected
    thave hDone : ⌜ terminated ∧ terminationDetected ⌝ ↝ ⌜ terminationDetected ⌝ by
      tclear * -
      tapply Lentil.leads_to_of_always_implies
      tmonotone
      unveil_temporal
      grind
    -- terminated splits into (terminated ∧ td) and (terminated ∧ ¬ td)
    thave hSplit : ⌜ terminated ⌝ ⇒ (⌜ terminated ∧ terminationDetected ⌝ ∨ ⌜ terminated ∧ ¬ terminationDetected ⌝) by
      tclear * -
      tmonotone
      unveil_temporal
      grind
    tapply Lentil.leads_to_conseq_lhs hSplit
    tapply Lentil.leads_to_or_lhs' hDone hWF

end Ewd998AsyncTerminationDetection
