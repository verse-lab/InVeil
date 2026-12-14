import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.«premise-selection».proofs.«bosco-byzantine-consensus-premises-off».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem Bosco

section
open Classical Bosco
open TLA

variable (proc pcT : Type)
  [Inhabited proc] [Inhabited pcT]
  [pcTLabels : pcT_EnumClass pcT]

local notation "OriginalSystem" => relationalTransitionSystem proc (Finset proc) pcT

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem BoscoByzantineConsensusPremisesOffSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      TypeOK th s ∧ Lemma3_0 th s ∧ Lemma3_1 th s ∧ Lemma4_0 th s ∧ Lemma4_1 th s ∧ NoThrow th s
      := by
  intro th s reached
  have inv := Bosco.HeadCorrect proc pcT th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1, noThrow⟩

-- Check that BoscoByzantineConsensusPremisesOffSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for Bosco.
#chain_audit BoscoByzantineConsensusPremisesOffSafety certificate Bosco
end
