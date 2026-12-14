import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».Original
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».V1
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».V3
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».V4
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».V5
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».V6
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».V7
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».V8
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».V9
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».V10
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».V11
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».Steps.Step0Share
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».Steps.GhostHistory2
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».Steps.WeakenCommit
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».Steps.ReadSent
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».Steps.NetAndTerm
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».Steps.DropNetwork
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».Steps.GhostCommits
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».Steps.VoteClauses
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».Steps.CrashKeepsVote
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».Steps.VotePersist
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».Steps.DropPersistedVote
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».Steps.GhostTermLeader

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem HashicorpRaft_v0

section
open Classical HashicorpRaft_v0
open TLA

variable (server value role logEntry message electionRec commitRec messageBag commitSet
  electionSet : Type)
  [Inhabited server] [Inhabited value] [Inhabited role]
  [Inhabited logEntry] [Inhabited message] [Inhabited electionRec]
  [Inhabited commitRec] [Inhabited messageBag] [Inhabited commitSet]
  [Inhabited electionSet]
  [TLA.BagMembership message messageBag]
  [TLA.FinSet commitRec commitSet]
  [TLA.FinSet electionRec electionSet]
  [roleLabels : role_EnumClass role]

local notation "OriginalSystem" => relationalTransitionSystem server value (Finset server) role
  logEntry (List logEntry) message electionRec commitRec messageBag commitSet electionSet

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem HashicorpRaftChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      ElectionSafety th s ∧ LogMatching th s ∧ LeaderCompleteness th s ∧ StateMachineSafety th s
      ∧ CommittedEntriesPreserved th s ∧ ConfigurationSafety th s ∧ NoThrow th s := by
  intro th s reached

  -- Step0Share takes a reachable state of HashicorpRaft_v0 to one of HashicorpRaft_v1.
  have simulation₁ := Step0Share.simulation server value (Finset server) role logEntry (List
    logEntry) message electionRec commitRec messageBag commitSet electionSet
  obtain ⟨th₁, s₁, reached₁, mapTh₁, mapState₁, coupled₁⟩ :=
    VeilChain.sim_covers simulation₁ (VeilChain.true_invariant _) th s reached

  -- GhostHistory2 takes a reachable state of HashicorpRaft_v1 to one of HashicorpRaft_v3.
  obtain ⟨th₃, s₃, reached₃, eraseTh₃, eraseState₃⟩ :=
    GhostHistory2.covers server value (Finset server) logEntry (List logEntry) message
      electionRec commitRec messageBag commitSet electionSet th₁ s₁ reached₁

  -- WeakenCommit takes a reachable state of HashicorpRaft_v3 to one of HashicorpRaft_v4.
  have simulation₄ := WeakenCommit.simulation server value (Finset server) logEntry (List
    logEntry) message electionRec commitRec messageBag commitSet electionSet
  obtain ⟨th₄, s₄, reached₄, mapTh₄, mapState₄, coupled₄⟩ :=
    VeilChain.sim_covers simulation₄ (VeilChain.true_invariant _) th₃ s₃ reached₃

  -- ReadSent takes a reachable state of HashicorpRaft_v4 to one of HashicorpRaft_v5.
  have simulation₅ := ReadSent.simulation server value (Finset server) logEntry (List logEntry)
    message electionRec commitRec messageBag commitSet electionSet
  obtain ⟨th₅, s₅, reached₅, mapTh₅, mapState₅, coupled₅⟩ :=
    VeilChain.sim_covers simulation₅ (NetAndTerm server value (Finset server) logEntry (List
      logEntry) message electionRec commitRec messageBag commitSet electionSet) th₄ s₄ reached₄

  -- DropNetwork takes a reachable state of HashicorpRaft_v5 to one of HashicorpRaft_v6.
  have simulation₆ := DropNetwork.simulation server value (Finset server) logEntry (List
    logEntry) message electionRec commitRec messageBag commitSet electionSet
  obtain ⟨th₆, s₆, reached₆, mapTh₆, mapState₆, coupled₆⟩ :=
    VeilChain.sim_covers simulation₆ (VeilChain.true_invariant _) th₅ s₅ reached₅

  -- GhostCommits takes a reachable state of HashicorpRaft_v6 to one of HashicorpRaft_v7.
  obtain ⟨th₇, s₇, reached₇, eraseTh₇, eraseState₇⟩ :=
    GhostCommits.covers server value (Finset server) logEntry (List logEntry) message
      electionRec commitRec commitSet electionSet th₆ s₆ reached₆

  -- VoteClauses takes a reachable state of HashicorpRaft_v7 to one of HashicorpRaft_v8.
  have simulation₈ := VoteClauses.simulation server value (Finset server) logEntry (List
    logEntry) message electionRec commitRec commitSet electionSet
  obtain ⟨th₈, s₈, reached₈, mapTh₈, mapState₈, coupled₈⟩ :=
    VeilChain.sim_covers simulation₈ (VeilChain.true_invariant _) th₇ s₇ reached₇

  -- CrashKeepsVote takes a reachable state of HashicorpRaft_v8 to one of HashicorpRaft_v9.
  have simulation₉ := CrashKeepsVote.simulation server value (Finset server) logEntry (List
    logEntry) message electionRec commitRec commitSet electionSet
  obtain ⟨th₉, s₉, reached₉, mapTh₉, mapState₉, coupled₉⟩ :=
    VeilChain.sim_covers simulation₉ (VotePersist server value (Finset server) logEntry (List
      logEntry) message electionRec commitRec commitSet electionSet) th₈ s₈ reached₈

  -- DropPersistedVote takes a reachable state of HashicorpRaft_v9 to one of HashicorpRaft_v10.
  have simulation₁₀ := DropPersistedVote.simulation server value (Finset server) logEntry (List
    logEntry) message electionRec commitRec commitSet electionSet
  obtain ⟨th₁₀, s₁₀, reached₁₀, mapTh₁₀, mapState₁₀, coupled₁₀⟩ :=
    VeilChain.sim_covers simulation₁₀ (VeilChain.true_invariant _) th₉ s₉ reached₉

  -- GhostTermLeader takes a reachable state of HashicorpRaft_v10 to one of HashicorpRaft_v11.
  obtain ⟨th₁₁, s₁₁, reached₁₁, eraseTh₁₁, eraseState₁₁⟩ :=
    GhostTermLeader.covers server value (Finset server) logEntry (List logEntry) message
      electionRec commitRec commitSet electionSet th₁₀ s₁₀ reached₁₀

  -- Apply the head certificate and project the requested properties.
  have inv := HashicorpRaft_v11.HeadCorrect server value logEntry message electionRec commitRec
    commitSet electionSet th₁₁ s₁₁ reached₁₁
  have safe₁₁ : GhostTermLeader.targetProperty server value (Finset server) logEntry (List
      logEntry) message electionRec commitRec commitSet electionSet th₁₁ s₁₁ :=
    ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1, inv.2.2.2.2.2.1, inv.2.2.2.2.2.2.1, trivial⟩

  -- Transfer safety from HashicorpRaft_v11 back to HashicorpRaft_v10.
  have safe₁₀ := GhostTermLeader.propertyTransport server value (Finset server) logEntry (List
    logEntry) message electionRec commitRec commitSet electionSet th₁₀ s₁₀
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₁₀)
    ⟨th₁₁, s₁₁, eraseTh₁₁, eraseState₁₁, safe₁₁⟩

  -- Transfer safety from HashicorpRaft_v10 back to HashicorpRaft_v9.
  rw [mapTh₁₀, mapState₁₀] at safe₁₀
  have safe₉ := DropPersistedVote.propertyTransport server value (Finset server) logEntry (List
    logEntry) message electionRec commitRec commitSet electionSet th₉ s₉
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₉)
    ⟨safe₁₀, coupled₁₀⟩

  -- Transfer safety from HashicorpRaft_v9 back to HashicorpRaft_v8.
  rw [mapTh₉, mapState₉] at safe₉
  have safe₈ := CrashKeepsVote.propertyTransport server value (Finset server) logEntry (List
    logEntry) message electionRec commitRec commitSet electionSet th₈ s₈
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₈)
    ⟨safe₉, coupled₉⟩

  -- Transfer safety from HashicorpRaft_v8 back to HashicorpRaft_v7.
  rw [mapTh₈, mapState₈] at safe₈
  have safe₇ := VoteClauses.propertyTransport server value (Finset server) logEntry (List
    logEntry) message electionRec commitRec commitSet electionSet th₇ s₇
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₇)
    ⟨safe₈, coupled₈⟩

  -- Transfer safety from HashicorpRaft_v7 back to HashicorpRaft_v6.
  have safe₆ := GhostCommits.propertyTransport server value (Finset server) logEntry (List
    logEntry) message electionRec commitRec commitSet electionSet th₆ s₆
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₆)
    ⟨th₇, s₇, eraseTh₇, eraseState₇, safe₇⟩

  -- Transfer safety from HashicorpRaft_v6 back to HashicorpRaft_v5.
  rw [mapTh₆, mapState₆] at safe₆
  have safe₅ := DropNetwork.propertyTransport server value (Finset server) logEntry (List
    logEntry) message electionRec commitRec messageBag commitSet electionSet th₅ s₅
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₅)
    ⟨safe₆, coupled₆⟩

  -- Transfer safety from HashicorpRaft_v5 back to HashicorpRaft_v4.
  rw [mapTh₅, mapState₅] at safe₅
  have safe₄ := ReadSent.propertyTransport server value (Finset server) logEntry (List logEntry)
    message electionRec commitRec messageBag commitSet electionSet th₄ s₄
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₄)
    ⟨safe₅, coupled₅⟩

  -- Transfer safety from HashicorpRaft_v4 back to HashicorpRaft_v3.
  rw [mapTh₄, mapState₄] at safe₄
  have safe₃ := WeakenCommit.propertyTransport server value (Finset server) logEntry (List
    logEntry) message electionRec commitRec messageBag commitSet electionSet th₃ s₃
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₃)
    ⟨safe₄, coupled₄⟩

  -- Transfer safety from HashicorpRaft_v3 back to HashicorpRaft_v1.
  have safe₁ := GhostHistory2.propertyTransport server value (Finset server) logEntry (List
    logEntry) message electionRec commitRec messageBag commitSet electionSet th₁ s₁
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₁)
    ⟨th₃, s₃, eraseTh₃, eraseState₃, safe₃⟩

  -- Transfer safety from HashicorpRaft_v1 back to HashicorpRaft_v0.
  rw [mapTh₁, mapState₁] at safe₁
  have safe := Step0Share.propertyTransport server value (Finset server) role logEntry (List
    logEntry) message electionRec commitRec messageBag commitSet electionSet th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨safe₁, coupled₁⟩

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨safe.1, safe.2.1, safe.2.2.1, safe.2.2.2.1, safe.2.2.2.2.1, safe.2.2.2.2.2.1, safe.2.2.2.2.2.2.1⟩
  exact ⟨safe.1, safe.2.1, safe.2.2.1, safe.2.2.2.1, safe.2.2.2.2.1, safe.2.2.2.2.2.1, noThrow⟩

-- Check that HashicorpRaftChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for HashicorpRaft_v11.
#chain_audit HashicorpRaftChainSafety certificate HashicorpRaft_v11
end
