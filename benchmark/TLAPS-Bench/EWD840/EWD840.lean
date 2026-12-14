import VeilRefinement.Frontend

/-! Translation of EWD840. The rank map identifies the node carrier
with the source interval 0..N-1. -/
veil module Ewd840Concrete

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end Ewd840Concrete
