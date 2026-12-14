import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«b-tree-chain».Original
import results.«TLAPS-Bench».proofs.«b-tree-chain».V1
import results.«TLAPS-Bench».proofs.«b-tree-chain».Steps.AddGhostTree

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem Btree_v0

section
open Classical Btree_v0
open TLA

variable (node nodeSet key keySet val keyTable childTable valueTable nodeTable routeTable
  nodeStack stateT opT argsT : Type)
  [Inhabited node] [Inhabited nodeSet] [Inhabited key]
  [Inhabited keySet] [Inhabited val] [Inhabited keyTable]
  [Inhabited childTable] [Inhabited valueTable] [Inhabited nodeTable]
  [Inhabited routeTable] [Inhabited nodeStack] [Inhabited stateT]
  [Inhabited opT] [Inhabited argsT]
  [TLA.FinSet key keySet]
  [stateTLabels : stateT_EnumClass stateT]
  [opTLabels : opT_EnumClass opT]
  [argsTLabels : argsT_EnumClass argsT]

local notation "OriginalSystem" => relationalTransitionSystem node nodeSet key keySet val
  keyTable childTable valueTable nodeTable routeTable nodeStack stateT opT argsT

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem BTreeChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      TypeOk th s ∧ InnersMustHaveLast th s ∧ LeavesCantHaveLast th s ∧ KeyOrderPreserved th s ∧
      KeysInLeavesAreUnique th s ∧ NoThrow th s := by
  intro th s reached
  letI : Btree_v1.stateT_EnumClass stateT := { stateTLabels with }
  letI : Btree_v1.opT_EnumClass opT := { opTLabels with }
  letI : Btree_v1.argsT_EnumClass argsT := { argsTLabels with }

  -- AddGhostTree takes a reachable state of Btree_v0 to one of Btree_v1.
  obtain ⟨th₁, s₁, reached₁, eraseTh₁, eraseState₁⟩ :=
    AddGhostTree.covers node nodeSet key keySet val keyTable childTable valueTable nodeTable
      routeTable nodeStack stateT opT argsT th s reached

  -- Apply the head certificate and project the requested properties.
  have inv := Btree_v1.HeadCorrect node nodeSet key keySet val keyTable childTable valueTable
    nodeTable routeTable nodeStack stateT opT argsT th₁ s₁ reached₁
  have safe₁ : AddGhostTree.targetProperty node nodeSet key keySet val keyTable childTable
      valueTable nodeTable routeTable nodeStack stateT opT argsT th₁ s₁ :=
    ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1, trivial⟩

  -- Transfer safety from Btree_v1 back to Btree_v0.
  have safe := AddGhostTree.propertyTransport node nodeSet key keySet val keyTable childTable
    valueTable nodeTable routeTable nodeStack stateT opT argsT th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨th₁, s₁, eraseTh₁, eraseState₁, safe₁⟩

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨safe.1, safe.2.1, safe.2.2.1, safe.2.2.2.1, safe.2.2.2.2.1⟩
  exact ⟨safe.1, safe.2.1, safe.2.2.1, safe.2.2.2.1, safe.2.2.2.2.1, noThrow⟩

-- Check that BTreeChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for Btree_v1.
#chain_audit BTreeChainSafety certificate Btree_v1
end
