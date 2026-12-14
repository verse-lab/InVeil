import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.«given-invariant».proofs.«hashicorp-raft-given».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem HashicorpRaft

section
open Classical HashicorpRaft
open TLA

variable (server value role logEntry message electionRec commitRec : Type)
  [Inhabited server] [Inhabited value] [Inhabited role]
  [Inhabited logEntry] [Inhabited message] [Inhabited electionRec]
  [Inhabited commitRec]
  [roleLabels : role_EnumClass role]

local notation "OriginalSystem" => relationalTransitionSystem server value (Finset server) role
  logEntry (List logEntry) message electionRec commitRec

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem HashicorpRaftGivenSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      ElectionSafety th s ∧ LogMatching th s ∧ LeaderCompleteness th s ∧ StateMachineSafety th s
      ∧ CommittedEntriesPreserved th s ∧ ConfigurationSafety th s ∧ NoThrow th s := by
  intro th s reached
  have inv := HashicorpRaft.HeadCorrect server value role logEntry message electionRec commitRec th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1, inv.2.2.2.2.2.1, noThrow⟩

-- Check that HashicorpRaftGivenSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for HashicorpRaft.
#chain_audit HashicorpRaftGivenSafety certificate HashicorpRaft
end
