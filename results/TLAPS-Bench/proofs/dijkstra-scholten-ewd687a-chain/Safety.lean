import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«dijkstra-scholten-ewd687a-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem EWD687a

section
open Classical EWD687a

variable (proc : Type)
  [Inhabited proc]

local notation "OriginalSystem" => relationalTransitionSystem proc

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem DijkstraScholtenEwd687aChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      DT1Inv th s ∧ NoThrow th s := by
  intro th s reached
  have inv := EWD687a.HeadCorrect proc th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that DijkstraScholtenEwd687aChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for EWD687a.
#chain_audit DijkstraScholtenEwd687aChainSafety certificate EWD687a
end
