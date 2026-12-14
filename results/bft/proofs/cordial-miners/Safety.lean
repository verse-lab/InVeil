import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.bft.proofs.«cordial-miners».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem CordialMiners

section
open Classical CordialMiners
open TLA

variable (proc procSet rnd wave block vertex vset wseq : Type)
  [Inhabited proc] [Inhabited procSet] [Inhabited rnd]
  [Inhabited wave] [Inhabited block] [Inhabited vertex]
  [Inhabited vset] [Inhabited wseq]
  [TLA.FinSet proc procSet]
  [TSet vertex vset]
  [TLA.LawfulTSet vertex vset]
  [TLA.TSeq wave wseq]

local notation "OriginalSystem" => relationalTransitionSystem proc procSet rnd wave block vertex
  vset wseq

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem BFTCordialMinersSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      SafetyInv th s ∧ LeaderMonotonicity th s ∧ LeaderConsistency th s ∧ NoThrow th s := by
  intro th s reached
  have inv := CordialMiners.HeadCorrect proc procSet rnd wave block vertex vset wseq th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, inv.2.2.1, noThrow⟩

-- Check that BFTCordialMinersSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for CordialMiners.
#chain_audit BFTCordialMinersSafety certificate CordialMiners
end
