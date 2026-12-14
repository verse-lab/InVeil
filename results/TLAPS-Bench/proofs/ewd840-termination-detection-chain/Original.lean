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
import VeilRefinement.Frontend
import VeilChain
import ShrinkVCPremises

/-! Translation of EWD840. The rank map identifies the node carrier
with the source interval 0..N-1. -/

veil module Ewd840

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type node
enum colorT = {white, black}

immutable individual numNodes : Nat
immutable function nodeIndex : node → Nat
immutable individual zeroNode : node
immutable individual lastNode : node
immutable function previousNode : node → node

relation active : node → Bool
function color : node → colorT
individual tpos : node
individual tcolor : colorT

#gen_state

assumption [n_positive] numNodes ≥ 1
assumption [index_in_range] ∀ i : node, nodeIndex i < numNodes
assumption [index_injective] ∀ i j : node, nodeIndex i = nodeIndex j → i = j
assumption [index_onto] ∀ k : Nat, k < numNodes → ∃ i : node, nodeIndex i = k
assumption [index_zero] nodeIndex zeroNode = 0
assumption [index_last] nodeIndex lastNode = numNodes - 1
assumption [index_predecessor]
  ∀ i : node, i ≠ zeroNode → nodeIndex (previousNode i) + 1 = nodeIndex i

after_init {
  active I := *
  color I := *
  tpos := zeroNode
  tcolor := black
}

action InitiateProbe {
  require tpos = zeroNode
  require tcolor = black ∨ color zeroNode = black
  tpos := lastNode
  tcolor := white
  color zeroNode := white
}

action PassToken (i : node) {
  require i ≠ zeroNode
  require tpos = i
  require ¬ active i ∨ color i = black ∨ tcolor = black
  tpos := previousNode i
  tcolor := if color i = black then black else tcolor
  color i := white
}

action SendMsg (i j : node) {
  require active i
  require i ≠ j
  active j := true
  if nodeIndex i < nodeIndex j then
    color i := black
}

action Deactivate (i : node) {
  require active i
  active i := false
}

safety [TerminationDetection]
  (tpos = zeroNode ∧ tcolor = white ∧ color zeroNode = white ∧ ¬ active zeroNode) →
    ∀ i : node, ¬ active i

-- The build's draft invariant
-- Dijkstra's EWD840 invariant: either every node beyond the token (higher index)
-- is passive, or some node at or below the token is black, or the token is black.
invariant [token_inv]
  (∀ I, nodeIndex tpos < nodeIndex I → ¬ active I) ∨
  (∃ j, nodeIndex j ≤ nodeIndex tpos ∧ color j = black) ∨
  tcolor = black

-- Facts about the immutable index map (from the assumptions), stated as clauses so
-- the goals that need them (InitiateProbe, PassToken, safety) get them directly.
invariant [last_is_max] ∀ I, nodeIndex I ≤ nodeIndex lastNode
invariant [zero_is_min] ∀ I, nodeIndex I ≤ nodeIndex zeroNode → I = zeroNode
invariant [prev_below] ∀ I, I ≠ zeroNode → nodeIndex (previousNode I) + 1 = nodeIndex I
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/ewd840-termination-detection-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end Ewd840
