import VeilRefinement.Frontend

/-! Translation of `AsyncTerminationDetection_proof/AsyncTerminationDetection.tla`
    (re-exported by `AsyncTerminationDetection_proofDefs.tla`) and its `Safe`
    property, asserted as theorem `Safety == Init /\ [][Next]_vars => []Safe`
    in `AsyncTerminationDetection_proof.tla`.

    The carrier is bijective to the source interval `0..N-1`.
    This executable counterpart checks two nodes with at most two pending
    messages per node. The proof model keeps the original unbounded counters. -/
veil module Ewd998AsyncTerminationDetectionConcrete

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
  require pending j < 2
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

-- INVEIL_INVARIANTS
#gen_spec
def configuredTheory : Theory (Fin 2) :=
  { numNodes := 2
    indexOf := Fin.val
    nodeAt := fun i => if h : i < 2 then ⟨i, h⟩ else 0 }

theorem executableAssumptions :
    Assumptions (ρ := Theory (Fin 2)) (Fin 2) configuredTheory := by
  simp [Assumptions, configuredTheory, readFrom, n_positive, index_range, index_section,
    index_retraction]
  intro i hi
  simp [hi]

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := Theory (Fin 2)) (Fin 2) configuredTheory) :=
  ⟨executableAssumptions⟩

-- INVEIL_CHECK
#register_module

end Ewd998AsyncTerminationDetectionConcrete
