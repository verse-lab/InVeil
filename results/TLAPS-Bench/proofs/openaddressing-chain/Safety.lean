import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«openaddressing-chain».Original
import results.«TLAPS-Bench».proofs.«openaddressing-chain».V1
import results.«TLAPS-Bench».proofs.«openaddressing-chain».Steps.GhostSlot

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem OpenAddress_v0

section
open Classical OpenAddress_v0
open TLA

variable (writer pcT : Type)
  [Inhabited writer] [Inhabited pcT]
  [pcTLabels : pcT_EnumClass pcT]

local notation "OriginalSystem" => relationalTransitionSystem writer (List Int) pcT

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem OpenaddressingChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      CompleteAsSafety th s ∧ Consistent th s ∧ Contains th s ∧ Duplicates th s ∧ Sorted th s ∧
      NoThrow th s := by
  intro th s reached
  letI : OpenAddress_v1.pcT_EnumClass pcT := { pcTLabels with }

  -- GhostSlot takes a reachable state of OpenAddress_v0 to one of OpenAddress_v1.
  obtain ⟨th₁, s₁, reached₁, eraseTh₁, eraseState₁⟩ :=
    GhostSlot.covers writer (List Int) pcT th s reached

  -- Apply the head certificate and project the requested properties.
  have inv := OpenAddress_v1.HeadCorrect writer pcT th₁ s₁ reached₁
  have safe₁ : GhostSlot.targetProperty writer (List Int) pcT th₁ s₁ :=
    ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1, trivial⟩

  -- Transfer safety from OpenAddress_v1 back to OpenAddress_v0.
  have safe := GhostSlot.propertyTransport writer (List Int) pcT th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨th₁, s₁, eraseTh₁, eraseState₁, safe₁⟩

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨safe.1, safe.2.1, safe.2.2.1, safe.2.2.2.1, safe.2.2.2.2.1⟩
  exact ⟨safe.1, safe.2.1, safe.2.2.1, safe.2.2.2.1, safe.2.2.2.2.1, noThrow⟩

-- Check that OpenaddressingChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for OpenAddress_v1.
#chain_audit OpenaddressingChainSafety certificate OpenAddress_v1
end
