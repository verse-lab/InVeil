import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.«premise-selection».proofs.«hashicorp-raft-premises-off».Original
import results.ablation.«premise-selection».proofs.«hashicorp-raft-premises-off».V3
import results.ablation.«premise-selection».proofs.«hashicorp-raft-premises-off».V4
import results.ablation.«premise-selection».proofs.«hashicorp-raft-premises-off».V5
import results.ablation.«premise-selection».proofs.«hashicorp-raft-premises-off».V6
import results.ablation.«premise-selection».proofs.«hashicorp-raft-premises-off».V7
import results.ablation.«premise-selection».proofs.«hashicorp-raft-premises-off».V8
import results.ablation.«premise-selection».proofs.«hashicorp-raft-premises-off».V9
import results.ablation.«premise-selection».proofs.«hashicorp-raft-premises-off».Steps.DropDeadStateC
import results.ablation.«premise-selection».proofs.«hashicorp-raft-premises-off».Steps.AddHistoryGhosts
import results.ablation.«premise-selection».proofs.«hashicorp-raft-premises-off».Steps.AddSentGhost
import results.ablation.«premise-selection».proofs.«hashicorp-raft-premises-off».Steps.NetworkAsSentSet
import results.ablation.«premise-selection».proofs.«hashicorp-raft-premises-off».Steps.NetCoupling
import results.ablation.«premise-selection».proofs.«hashicorp-raft-premises-off».Steps.CommitAnyQuorumIndex
import results.ablation.«premise-selection».proofs.«hashicorp-raft-premises-off».Steps.AddCommitTermGhost
import results.ablation.«premise-selection».proofs.«hashicorp-raft-premises-off».Steps.DropRedundantConfigLaw

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem HashicorpRaft_v0

section
open Classical HashicorpRaft_v0
open TLA

variable (server value role logEntry message electionRec commitRec : Type)
  [Inhabited server] [Inhabited value] [Inhabited role]
  [Inhabited logEntry] [Inhabited message] [Inhabited electionRec]
  [Inhabited commitRec]
  [roleLabels : role_EnumClass role]

local notation "OriginalSystem" => relationalTransitionSystem server value (Finset server) role
  logEntry (List logEntry) message electionRec commitRec

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem HashicorpRaftPremisesOffSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      ElectionSafety th s ∧ LogMatching th s ∧ LeaderCompleteness th s ∧ StateMachineSafety th s
      ∧ CommittedEntriesPreserved th s ∧ ConfigurationSafety th s ∧ NoThrow th s := by
  intro th s reached
  letI : HashicorpRaft_v3.role_EnumClass role := { roleLabels with }
  letI : HashicorpRaft_v4.role_EnumClass role := { roleLabels with }
  letI : HashicorpRaft_v5.role_EnumClass role := { roleLabels with }
  letI : HashicorpRaft_v6.role_EnumClass role := { roleLabels with }
  letI : HashicorpRaft_v7.role_EnumClass role := { roleLabels with }
  letI : HashicorpRaft_v8.role_EnumClass role := { roleLabels with }
  letI : HashicorpRaft_v9.role_EnumClass role := { roleLabels with }

  -- DropDeadStateC takes a reachable state of HashicorpRaft_v0 to one of HashicorpRaft_v3.
  have simulation₃ := DropDeadStateC.simulation server value (Finset server) role logEntry (List
    logEntry) message electionRec commitRec
  obtain ⟨th₃, s₃, reached₃, mapTh₃, mapState₃, coupled₃⟩ :=
    VeilChain.sim_covers simulation₃ (VeilChain.true_invariant _) th s reached

  -- AddHistoryGhosts takes a reachable state of HashicorpRaft_v3 to one of HashicorpRaft_v4.
  obtain ⟨th₄, s₄, reached₄, eraseTh₄, eraseState₄⟩ :=
    AddHistoryGhosts.covers server value (Finset server) role logEntry (List logEntry) message
      electionRec commitRec th₃ s₃ reached₃

  -- AddSentGhost takes a reachable state of HashicorpRaft_v4 to one of HashicorpRaft_v5.
  obtain ⟨th₅, s₅, reached₅, eraseTh₅, eraseState₅⟩ :=
    AddSentGhost.covers server value (Finset server) role logEntry (List logEntry) message
      electionRec commitRec th₄ s₄ reached₄

  -- NetworkAsSentSet takes a reachable state of HashicorpRaft_v5 to one of HashicorpRaft_v6.
  have simulation₆ := NetworkAsSentSet.simulation server value (Finset server) role logEntry
    (List logEntry) message electionRec commitRec
  obtain ⟨th₆, s₆, reached₆, mapTh₆, mapState₆, coupled₆⟩ :=
    VeilChain.sim_covers simulation₆ (NetCoupling server value (Finset server) role logEntry
      (List logEntry) message electionRec commitRec) th₅ s₅ reached₅

  -- CommitAnyQuorumIndex takes a reachable state of HashicorpRaft_v6 to one of HashicorpRaft_v7.
  have simulation₇ := CommitAnyQuorumIndex.simulation server value (Finset server) role logEntry
    (List logEntry) message electionRec commitRec
  obtain ⟨th₇, s₇, reached₇, mapTh₇, mapState₇, coupled₇⟩ :=
    VeilChain.sim_covers simulation₇ (VeilChain.true_invariant _) th₆ s₆ reached₆

  -- AddCommitTermGhost takes a reachable state of HashicorpRaft_v7 to one of HashicorpRaft_v8.
  obtain ⟨th₈, s₈, reached₈, eraseTh₈, eraseState₈⟩ :=
    AddCommitTermGhost.covers server value (Finset server) role logEntry (List logEntry) message
      electionRec commitRec th₇ s₇ reached₇

  -- DropRedundantConfigLaw takes a reachable state of HashicorpRaft_v8 to one of HashicorpRaft_v9.
  have simulation₉ := DropRedundantConfigLaw.simulation server value (Finset server) role
    logEntry (List logEntry) message electionRec commitRec
  obtain ⟨th₉, s₉, reached₉, mapTh₉, mapState₉, coupled₉⟩ :=
    VeilChain.sim_covers simulation₉ (VeilChain.true_invariant _) th₈ s₈ reached₈

  -- Apply the head certificate and project the requested properties.
  have inv := HashicorpRaft_v9.HeadCorrect server value role logEntry message electionRec
    commitRec th₉ s₉ reached₉
  have safe₉ : DropRedundantConfigLaw.targetProperty server value (Finset server) role logEntry
      (List logEntry) message electionRec commitRec th₉ s₉ :=
    ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1, inv.2.2.2.2.2.1, inv.2.2.2.2.2.2.1, trivial⟩

  -- Transfer safety from HashicorpRaft_v9 back to HashicorpRaft_v8.
  rw [mapTh₉, mapState₉] at safe₉
  have safe₈ := DropRedundantConfigLaw.propertyTransport server value (Finset server) role
    logEntry (List logEntry) message electionRec commitRec th₈ s₈
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₈)
    ⟨safe₉, coupled₉⟩

  -- Transfer safety from HashicorpRaft_v8 back to HashicorpRaft_v7.
  have safe₇ := AddCommitTermGhost.propertyTransport server value (Finset server) role logEntry
    (List logEntry) message electionRec commitRec th₇ s₇
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₇)
    ⟨th₈, s₈, eraseTh₈, eraseState₈, safe₈⟩

  -- Transfer safety from HashicorpRaft_v7 back to HashicorpRaft_v6.
  rw [mapTh₇, mapState₇] at safe₇
  have safe₆ := CommitAnyQuorumIndex.propertyTransport server value (Finset server) role
    logEntry (List logEntry) message electionRec commitRec th₆ s₆
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₆)
    ⟨safe₇, coupled₇⟩

  -- Transfer safety from HashicorpRaft_v6 back to HashicorpRaft_v5.
  rw [mapTh₆, mapState₆] at safe₆
  have safe₅ := NetworkAsSentSet.propertyTransport server value (Finset server) role logEntry
    (List logEntry) message electionRec commitRec th₅ s₅
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₅)
    ⟨safe₆, coupled₆⟩

  -- Transfer safety from HashicorpRaft_v5 back to HashicorpRaft_v4.
  have safe₄ := AddSentGhost.propertyTransport server value (Finset server) role logEntry (List
    logEntry) message electionRec commitRec th₄ s₄
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₄)
    ⟨th₅, s₅, eraseTh₅, eraseState₅, safe₅⟩

  -- Transfer safety from HashicorpRaft_v4 back to HashicorpRaft_v3.
  have safe₃ := AddHistoryGhosts.propertyTransport server value (Finset server) role logEntry
    (List logEntry) message electionRec commitRec th₃ s₃
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₃)
    ⟨th₄, s₄, eraseTh₄, eraseState₄, safe₄⟩

  -- Transfer safety from HashicorpRaft_v3 back to HashicorpRaft_v0.
  rw [mapTh₃, mapState₃] at safe₃
  have safe := DropDeadStateC.propertyTransport server value (Finset server) role logEntry (List
    logEntry) message electionRec commitRec th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨safe₃, coupled₃⟩

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨safe.1, safe.2.1, safe.2.2.1, safe.2.2.2.1, safe.2.2.2.2.1, safe.2.2.2.2.2.1, safe.2.2.2.2.2.2.1⟩
  exact ⟨safe.1, safe.2.1, safe.2.2.1, safe.2.2.2.1, safe.2.2.2.2.1, safe.2.2.2.2.2.1, noThrow⟩

-- Check that HashicorpRaftPremisesOffSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for HashicorpRaft_v9.
#chain_audit HashicorpRaftPremisesOffSafety certificate HashicorpRaft_v9
end
