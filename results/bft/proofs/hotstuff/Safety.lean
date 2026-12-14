import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.bft.proofs.hotstuff.Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem HotStuff

section
open Classical HotStuff

variable (block node quorum parentMap : Type)
  [Inhabited block] [Inhabited node] [Inhabited quorum]
  [Inhabited parentMap]
  [Membership node quorum]

local notation "OriginalSystem" => relationalTransitionSystem block node quorum parentMap

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem BFTHotstuffSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      Correct th s ∧ Safe th s ∧ NoThrow th s := by
  intro th s reached
  have inv := HotStuff.HeadCorrect block node quorum parentMap th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, noThrow⟩

-- Check that BFTHotstuffSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for HotStuff.
#chain_audit BFTHotstuffSafety certificate HotStuff
end
