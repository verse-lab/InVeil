import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.bft.proofs.hydrozoan.Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem Hydrozoan

section
open Classical Hydrozoan
open TLA

variable (node nset viewer rnd slot tag block bset : Type)
  [Inhabited node] [Inhabited nset] [Inhabited viewer]
  [Inhabited rnd] [Inhabited slot] [Inhabited tag]
  [Inhabited block] [Inhabited bset]
  [TLA.FinSet node nset]
  [TSet block bset]

local notation "OriginalSystem" => relationalTransitionSystem node nset viewer rnd slot tag
  block bset

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem BFTHydrozoanSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      decided_unique_commit th s ∧ decided_unique_commit_skip th s ∧ cert_unique th s ∧ NoThrow
      th s := by
  intro th s reached
  have inv := Hydrozoan.HeadCorrect node nset viewer rnd slot tag block bset th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, inv.2.2.1, noThrow⟩

-- Check that BFTHydrozoanSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for Hydrozoan.
#chain_audit BFTHydrozoanSafety certificate Hydrozoan
end
