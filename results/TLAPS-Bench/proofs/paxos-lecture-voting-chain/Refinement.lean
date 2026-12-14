import VeilRefinement.Goal
import results.«TLAPS-Bench».proofs.«paxos-lecture-voting-chain».Original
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
# PaxosTuringVoting refines PaxosTuringConsensus

The simulation uses the invariant already proved for the concrete protocol.
-/

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option veil.smt.trust false

/-! ## Abstract model -/

/-! The abstract Init and Next of the instantiated consensus specification. -/
veil module PaxosTuringConsensus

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

end PaxosTuringConsensus

/-! ## Refinement map -/

refinement_map ConsensusRefinement {
  sorts value := value
  theory_map th => { isValue := th.isValue }
  state_map c => { chosen := fun v => decide (th.isValue v ∧ ∃ b, b ≠ th.noBallot ∧
    ∃ q, th.isQuorum q ∧ ∀ a, th.member a q → c.vote a b v) }
}

#refinement_goal ConsensusRefinement : PaxosTuringVoting => PaxosTuringConsensus

/-! ## Forward simulation -/

open PaxosTuringVoting

theorem ConsensusRefinement.forwardSimulation : ConsensusRefinement.ProofObligation := by
  intro hInv
  unfold ConsensusRefinement.Obligation
  unfold ConsensusRefinement.BaselineInvariant at hInv
  intro value acceptor quorum ballot _ _ _ _ _ _ _ _
  constructor
  · intro th ha
    trivial
  · intro th s ha hi
    simp only [nextSimp, substateSimp] at hi ⊢
    change ({ vote := fun _ _ _ => false, maxBal := fun _ => th.noBallot } : State _) = s at hi
    subst hi
    change ({ chosen := fun _ => false } : PaxosTuringConsensus.State (PaxosTuringConsensus.FieldAbstractType value)) = _
    simp only [ConsensusRefinement.stateMap]
    have hQ : ∀ Q1 Q2 : quorum, th.isQuorum Q1 = true → th.isQuorum Q2 = true → ∃ a, th.member a Q1 = true ∧ th.member a Q2 = true := ha.2.1
    congr 1
    funext x
    symm
    rw [decide_eq_false_iff_not]
    rintro ⟨_, b, _, q, hq, hall⟩
    obtain ⟨a, ha1, _⟩ := hQ q q hq hq
    exact Bool.false_ne_true (hall a ha1)
  · intro th s lbl post ha hr hs
    have hrp : (relationalTransitionSystem value acceptor quorum ballot).reachable th post := .step _ _ hr ⟨lbl, hs⟩
    have hU : ∀ v1 v2 : value, (th.isValue v1 = true ∧ ∃ b, b ≠ th.noBallot ∧ ∃ q, th.isQuorum q = true ∧ ∀ a, th.member a q = true → post.vote a b v1 = true) → (th.isValue v2 = true ∧ ∃ b, b ≠ th.noBallot ∧ ∃ q, th.isQuorum q = true ∧ ∀ a, th.member a q = true → post.vote a b v2 = true) → v1 = v2 := (hInv value acceptor quorum ballot th post hrp).2.2.2.2
    have hmono : ∀ a b v, s.vote a b v = true → post.vote a b v = true := by
      cases lbl with
      | IncreaseMaxBal a =>
        simp only [nextSimp, substateSimp] at hs
        obtain ⟨_, x, _, _, rfl⟩ := hs
        intro a b v h; exact h
      | VoteFor a v =>
        simp only [nextSimp, substateSimp] at hs
        obtain ⟨_, _, x, _, _, _, _, _, rfl⟩ := hs
        intro a' b' v' h; simp [h]
      | stutter =>
        simp only [nextSimp, substateSimp] at hs
        subst hs
        intro a b v h; exact h
    have hmonoC : ∀ v, (th.isValue v = true ∧ ∃ b, b ≠ th.noBallot ∧ ∃ q, th.isQuorum q = true ∧ ∀ a, th.member a q = true → s.vote a b v = true) → (th.isValue v = true ∧ ∃ b, b ≠ th.noBallot ∧ ∃ q, th.isQuorum q = true ∧ ∀ a, th.member a q = true → post.vote a b v = true) := by
      rintro v ⟨hv, b, hb, q, hq, hall⟩
      exact ⟨hv, b, hb, q, hq, fun a ham => hmono _ _ _ (hall a ham)⟩
    by_cases hnew : ∃ v, (th.isValue v = true ∧ ∃ b, b ≠ th.noBallot ∧ ∃ q, th.isQuorum q = true ∧ ∀ a, th.member a q = true → post.vote a b v = true) ∧ ¬ (th.isValue v = true ∧ ∃ b, b ≠ th.noBallot ∧ ∃ q, th.isQuorum q = true ∧ ∀ a, th.member a q = true → s.vote a b v = true)
    · left
      obtain ⟨v, hv1, hv2⟩ := hnew
      refine ⟨PaxosTuringConsensus.Label.Choose v, ?_⟩
      simp only [nextSimp, substateSimp, ConsensusRefinement.stateMap, ConsensusRefinement.theoryMap]
      refine ⟨hv1.1, ?_, ?_⟩
      · intro w hw
        have hwv := hU w v (hmonoC w hw) hv1
        subst hwv
        exact hv2 hw
      · congr 1
        funext x
        apply decide_eq_decide.mpr
        constructor
        · rintro rfl
          exact hv1
        · intro hx
          exact hU x v hx hv1
    · right
      simp only [ConsensusRefinement.stateMap]
      congr 1
      funext x
      apply decide_eq_decide.mpr
      constructor
      · intro hx
        exact hmonoC x hx
      · intro hx
        by_contra hn
        exact hnew ⟨x, hx, hn⟩

/-- The concrete protocol simulates the target under the specified refinement map. -/
theorem ConsensusRefinement.refines : ConsensusRefinement.Obligation := by
  apply ConsensusRefinement.forwardSimulation
  unfold ConsensusRefinement.BaselineInvariant
  intros
  apply PaxosTuringVoting.HeadCorrect
  assumption

#chain_audit ConsensusRefinement.refines certificate PaxosTuringVoting
