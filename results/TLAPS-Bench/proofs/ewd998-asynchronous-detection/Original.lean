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

/-! Translation of `AsyncTerminationDetection_proof/AsyncTerminationDetection.tla`
    (re-exported by `AsyncTerminationDetection_proofDefs.tla`) and its `Safe`
    property, asserted as theorem `Safety == Init /\ [][Next]_vars => []Safe`
    in `AsyncTerminationDetection_proof.tla`.

    The carrier is bijective to the source interval `0..N-1`.
    Pending counts remain natural numbers in every configuration. -/
veil module Ewd998AsyncTerminationDetection

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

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

-- Baseline clauses for Ewd998AsyncTerminationDetection.
--
-- Argument (representation vs. protocol):
--  * Safe (model): terminationDetected → terminated. Inductive on its own:
--    every action that can falsify `terminated` (Terminate leaving a node
--    active, SendMsg, RcvMsg) is enabled only in a non-terminated pre-state,
--    where Safe gives ¬ terminationDetected; Terminate's `td && b` then stays
--    false, and SendMsg/RcvMsg leave td alone.
--  * Quiescence (model): prev_* hold the pre-state's active/pending; from a
--    terminated pre-state no action changes active/pending, so the post-state
--    is terminated. Follows from the transition alone.
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/ewd998-asynchronous-detection/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end Ewd998AsyncTerminationDetection
