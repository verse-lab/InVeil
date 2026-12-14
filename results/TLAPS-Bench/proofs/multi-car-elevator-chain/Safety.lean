import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«multi-car-elevator-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem MultiCarElevator

section
open Classical MultiCarElevator
open TLA

variable (person elevator direction peopleMap positionMap serviceMap waitingMap location
  personRec position : Type)
  [Inhabited person] [Inhabited elevator] [Inhabited direction]
  [Inhabited peopleMap] [Inhabited positionMap] [Inhabited serviceMap]
  [Inhabited waitingMap] [Inhabited location] [Inhabited personRec]
  [Inhabited position]
  [directionLabels : direction_EnumClass direction]

local notation "OriginalSystem" => relationalTransitionSystem person elevator direction
  peopleMap positionMap (Finset person) serviceMap waitingMap (Finset elevator) location
  personRec position

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem MultiCarElevatorChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      SafetyInvariant th s ∧ NoThrow th s := by
  intro th s reached
  have inv := MultiCarElevator.HeadCorrect person elevator direction peopleMap positionMap serviceMap waitingMap location personRec position th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that MultiCarElevatorChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for MultiCarElevator.
#chain_audit MultiCarElevatorChainSafety certificate MultiCarElevator
end
