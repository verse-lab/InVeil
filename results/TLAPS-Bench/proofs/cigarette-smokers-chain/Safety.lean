import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«cigarette-smokers-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem CigaretteSmokers

section
open Classical CigaretteSmokers
open TLA

variable (ingredient : Type)
  [Inhabited ingredient]

local notation "OriginalSystem" => relationalTransitionSystem ingredient (Finset ingredient)

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem CigaretteSmokersChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      AtMostOne th s ∧ NoThrow th s := by
  intro th s reached
  have inv := CigaretteSmokers.HeadCorrect ingredient th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that CigaretteSmokersChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for CigaretteSmokers.
#chain_audit CigaretteSmokersChainSafety certificate CigaretteSmokers
end
