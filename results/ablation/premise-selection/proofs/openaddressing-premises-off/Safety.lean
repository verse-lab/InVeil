import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.«premise-selection».proofs.«openaddressing-premises-off».Original
import results.ablation.«premise-selection».proofs.«openaddressing-premises-off».V1
import results.ablation.«premise-selection».proofs.«openaddressing-premises-off».V2
import results.ablation.«premise-selection».proofs.«openaddressing-premises-off».V3
import results.ablation.«premise-selection».proofs.«openaddressing-premises-off».V4
import results.ablation.«premise-selection».proofs.«openaddressing-premises-off».Steps.AbstractArith
import results.ablation.«premise-selection».proofs.«openaddressing-premises-off».Steps.GhostWaitCount
import results.ablation.«premise-selection».proofs.«openaddressing-premises-off».Steps.WaitInsExclusive
import results.ablation.«premise-selection».proofs.«openaddressing-premises-off».Steps.WaitCount
import results.ablation.«premise-selection».proofs.«openaddressing-premises-off».Steps.DropWaitCount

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
theorem OpenaddressingPremisesOffSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      CompleteAsSafety th s ∧ Consistent th s ∧ Contains th s ∧ Duplicates th s ∧ Sorted th s ∧
      NoThrow th s := by
  intro th s reached
  letI : OpenAddress_v1.pcT_EnumClass pcT := { pcTLabels with }
  letI : OpenAddress_v2.pcT_EnumClass pcT := { pcTLabels with }
  letI : OpenAddress_v3.pcT_EnumClass pcT := { pcTLabels with }
  letI : OpenAddress_v4.pcT_EnumClass pcT := { pcTLabels with }

  -- AbstractArith takes a reachable state of OpenAddress_v0 to one of OpenAddress_v1.
  have simulation₁ := AbstractArith.simulation writer (List Int) pcT
  obtain ⟨th₁, s₁, reached₁, mapTh₁, mapState₁, coupled₁⟩ :=
    VeilChain.sim_covers simulation₁ (VeilChain.true_invariant _) th s reached

  -- GhostWaitCount takes a reachable state of OpenAddress_v1 to one of OpenAddress_v2.
  obtain ⟨th₂, s₂, reached₂, eraseTh₂, eraseState₂⟩ :=
    GhostWaitCount.covers writer (List Int) pcT th₁ s₁ reached₁

  -- WaitInsExclusive takes a reachable state of OpenAddress_v2 to one of OpenAddress_v3.
  have simulation₃ := WaitInsExclusive.simulation writer (List Int) pcT
  obtain ⟨th₃, s₃, reached₃, mapTh₃, mapState₃, coupled₃⟩ :=
    VeilChain.sim_covers simulation₃ (WaitCount writer (List Int) pcT) th₂ s₂ reached₂

  -- DropWaitCount takes a reachable state of OpenAddress_v3 to one of OpenAddress_v4.
  have simulation₄ := DropWaitCount.simulation writer (List Int) pcT
  obtain ⟨th₄, s₄, reached₄, mapTh₄, mapState₄, coupled₄⟩ :=
    VeilChain.sim_covers simulation₄ (VeilChain.true_invariant _) th₃ s₃ reached₃

  -- Apply the head certificate and project the requested properties.
  have inv := OpenAddress_v4.HeadCorrect writer pcT th₄ s₄ reached₄
  have safe₄ : DropWaitCount.targetProperty writer (List Int) pcT th₄ s₄ :=
    ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1, trivial⟩

  -- Transfer safety from OpenAddress_v4 back to OpenAddress_v3.
  rw [mapTh₄, mapState₄] at safe₄
  have safe₃ := DropWaitCount.propertyTransport writer (List Int) pcT th₃ s₃
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₃)
    ⟨safe₄, coupled₄⟩

  -- Transfer safety from OpenAddress_v3 back to OpenAddress_v2.
  rw [mapTh₃, mapState₃] at safe₃
  have safe₂ := WaitInsExclusive.propertyTransport writer (List Int) pcT th₂ s₂
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₂)
    ⟨safe₃, coupled₃⟩

  -- Transfer safety from OpenAddress_v2 back to OpenAddress_v1.
  have safe₁ := GhostWaitCount.propertyTransport writer (List Int) pcT th₁ s₁
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₁)
    ⟨th₂, s₂, eraseTh₂, eraseState₂, safe₂⟩

  -- Transfer safety from OpenAddress_v1 back to OpenAddress_v0.
  rw [mapTh₁, mapState₁] at safe₁
  have safe := AbstractArith.propertyTransport writer (List Int) pcT th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨safe₁, coupled₁⟩

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨safe.1, safe.2.1, safe.2.2.1, safe.2.2.2.1, safe.2.2.2.2.1⟩
  exact ⟨safe.1, safe.2.1, safe.2.2.1, safe.2.2.2.1, safe.2.2.2.2.1, noThrow⟩

-- Check that OpenaddressingPremisesOffSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for OpenAddress_v4.
#chain_audit OpenaddressingPremisesOffSafety certificate OpenAddress_v4
end
