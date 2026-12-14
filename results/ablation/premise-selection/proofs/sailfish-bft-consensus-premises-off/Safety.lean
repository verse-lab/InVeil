import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.«premise-selection».proofs.«sailfish-bft-consensus-premises-off».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem DagConsensusSailfish

section
open Classical DagConsensusSailfish
open TLA

variable (node dagStore vertexSet linearTable : Type)
  [Inhabited node] [Inhabited dagStore] [Inhabited vertexSet]
  [Inhabited linearTable]

local notation "OriginalSystem" => relationalTransitionSystem node (Finset node) dagStore
  vertexSet linearTable

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem SailfishBftConsensusPremisesOffSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      TypeOK th s ∧ Agreement th s ∧ Liveness th s ∧ NoThrow th s := by
  intro th s reached
  have inv := DagConsensusSailfish.HeadCorrect node dagStore vertexSet linearTable th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, inv.2.2.1, noThrow⟩

-- Check that SailfishBftConsensusPremisesOffSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for DagConsensusSailfish.
#chain_audit SailfishBftConsensusPremisesOffSafety certificate DagConsensusSailfish
end
