import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.bft.proofs.«dugong-decider».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem DugongDecider

section
open Classical DugongDecider
open TLA

variable (node nset rnd slot payload block bset obs : Type)
  [Inhabited node] [Inhabited nset] [Inhabited rnd]
  [Inhabited slot] [Inhabited payload] [Inhabited block]
  [Inhabited bset] [Inhabited obs]
  [TLA.FinSet node nset]
  [TSet block bset]

local notation "OriginalSystem" => relationalTransitionSystem node nset rnd slot payload block
  bset obs

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem BFTDugongDeciderSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      agree_commit th s ∧ agree_commit_skip th s ∧ NoThrow th s := by
  intro th s reached
  have inv := DugongDecider.HeadCorrect node nset rnd slot payload block bset obs th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, noThrow⟩

-- Check that BFTDugongDeciderSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for DugongDecider.
#chain_audit BFTDugongDeciderSafety certificate DugongDecider
end
