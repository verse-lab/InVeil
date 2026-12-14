import VeilRefinement.Goal
import results.«TLAPS-Bench».proofs.«consensus-voting-chain».Original
import VeilRefinement.Frontend
import Mathlib.Util.TermReduce
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.MinMax
import Mathlib.Data.Set.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest

/-!
# ConsensusVoting refines ConsensusConsensus

The simulation uses the invariant already proved for the concrete protocol.
-/

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option veil.smt.trust false

/-! ## Abstract model -/

/-! The abstract Init and Next of the instantiated consensus specification. -/
veil module ConsensusConsensus

-- CONSTANT Value
type value
immutable relation isValue : value → Bool

-- VARIABLE chosen
relation chosen : value → Bool

#gen_state

-- Init == chosen = {}
after_init {
  chosen V := false
}

-- Next == /\ chosen = {}
--         /\ \E v \in Value : chosen' = {v}
action Choose (v : value) {
  require isValue v
  require ∀ w, ¬ chosen w
  chosen V := V = v
}

set_option synthInstance.maxHeartbeats 0
#gen_spec
#register_module

end ConsensusConsensus

/-! ## Refinement map -/

refinement_map ConsensusRefinement {
  sorts value := value
  theory_map th => { isValue := th.isValue }
  state_map c => { chosen := fun v => decide (th.isValue v ∧ ∃ b, b ≠ th.noBallot ∧
    ∃ q, th.isQuorum q ∧ ∀ a, th.member a q → c.vote a b v) }
}

#refinement_goal ConsensusRefinement : ConsensusVoting => ConsensusConsensus

/-! ## Forward simulation -/

open ConsensusVoting

theorem ConsensusRefinement.forwardSimulation : ConsensusRefinement.ProofObligation := by
  intro hInv
  unfold ConsensusRefinement.Obligation
  intro value acceptor quorum ballot _ _ _ _ _ _ _ _
  constructor
  · intro th _
    trivial
  · intro th s ha hi
    simp only [relationalTransitionSystem, Init, nextSimp, actSimp, substateSimp] at hi
    change ({ vote := fun _ _ _ => false, maxBal := fun _ => th.noBallot } : State _) = s at hi
    subst hi
    simp only [relationalTransitionSystem, Assumptions] at ha
    obtain ⟨_, hQA, _⟩ := ha
    simp only [QuorumAssumption, id] at hQA
    simp only [ConsensusConsensus.relationalTransitionSystem, ConsensusConsensus.Init, nextSimp, actSimp, substateSimp, ConsensusRefinement.stateMap, ConsensusRefinement.theoryMap]
    change ({ chosen := fun _ => false } : ConsensusConsensus.State (ConsensusConsensus.FieldAbstractType value)) = _
    congr 1
    funext w
    symm
    rw [decide_eq_false_iff_not]
    rintro ⟨_, b, _, q, hq, hall⟩
    obtain ⟨a, ha1, _⟩ := hQA q q hq hq
    exact absurd (hall a ha1) (by simp)
  · intro th s lbl s' ha hr hs
    cases lbl
    case IncreaseMaxBal a =>
      simp only [nextSimp, substateSimp] at hs
      right
      obtain ⟨_, x, _, _, rfl⟩ := hs
      rfl
    case VoteFor a v =>
      have hr' := Veil.RelationalTransitionSystem.reachable.step s s' hr ⟨_, hs⟩
      unfold ConsensusRefinement.BaselineInvariant at hInv
      have hI' := hInv value acceptor quorum ballot th s' hr'
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨_, _, x, _, _, _, _, _, hpost⟩ := hs
      have hmono : ∀ a' b' v', s.vote a' b' v' = true → s'.vote a' b' v' = true := by
        intro a' b' v' h
        subst hpost
        simp [h]
      simp only [Invariants] at hI'
      obtain ⟨_, hCons, _⟩ := hI'
      simp only [Consistency, chosen, ChosenAt, id, readFrom] at hCons
      by_cases hall : ∀ w, (th.isValue w = true ∧ ∃ b, b ≠ th.noBallot ∧ ∃ q, th.isQuorum q = true ∧ ∀ a, th.member a q = true → s'.vote a b w = true) → (th.isValue w = true ∧ ∃ b, b ≠ th.noBallot ∧ ∃ q, th.isQuorum q = true ∧ ∀ a, th.member a q = true → s.vote a b w = true)
      · right
        simp only [ConsensusRefinement.stateMap]
        congr 1
        funext w
        rw [decide_eq_decide]
        constructor
        · rintro ⟨hv, b, hb, q, hq, hall'⟩
          exact ⟨hv, b, hb, q, hq, fun a ha => hmono _ _ _ (hall' a ha)⟩
        · exact hall w
      · left
        obtain ⟨w, hw⟩ := Classical.not_forall.mp hall
        obtain ⟨hw', hw⟩ := Classical.not_imp.mp hw
        refine ⟨.Choose w, ?_⟩
        simp only [ConsensusConsensus.relationalTransitionSystem, nextSimp, substateSimp, ConsensusRefinement.stateMap, ConsensusRefinement.theoryMap]
        refine ⟨hw'.1, ?_, ?_⟩
        · rintro u ⟨hu, b, hb, q, hq, hall'⟩
          have hu' : th.isValue u = true ∧ ∃ b, b ≠ th.noBallot ∧ ∃ q, th.isQuorum q = true ∧ ∀ a, th.member a q = true → s'.vote a b u = true :=
            ⟨hu, b, hb, q, hq, fun a ha => hmono _ _ _ (hall' a ha)⟩
          have huw := hCons u w ⟨hu', hw'⟩
          subst huw
          exact hw ⟨hu, b, hb, q, hq, hall'⟩
        · congr 1
          funext u
          rw [decide_eq_decide]
          constructor
          · rintro rfl
            exact hw'
          · intro hu
            exact hCons u w ⟨hu, hw'⟩
    case stutter =>
      simp only [nextSimp, substateSimp] at hs
      right
      subst hs
      rfl

/-- The concrete protocol simulates the target under the specified refinement map. -/
theorem ConsensusRefinement.refines : ConsensusRefinement.Obligation := by
  apply ConsensusRefinement.forwardSimulation
  unfold ConsensusRefinement.BaselineInvariant
  intros
  apply ConsensusVoting.HeadCorrect
  assumption

#chain_audit ConsensusRefinement.refines certificate ConsensusVoting
