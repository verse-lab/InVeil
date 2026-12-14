import VeilRefinement.Goal
import results.«TLAPS-Bench».proofs.«paxos-voting-chain».Original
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
# TlaplusPaxosVoting refines TlaplusPaxosConsensus

The simulation uses the invariant already proved for the concrete protocol.
-/

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option veil.smt.trust false

/-! ## Abstract model -/

/-! The abstract Init and Next of the instantiated consensus specification. -/
veil module TlaplusPaxosConsensus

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

end TlaplusPaxosConsensus

/-! ## Refinement map -/

refinement_map ConsensusRefinement {
  sorts value := value
  theory_map th => { isValue := th.isValue }
  state_map c => { chosen := fun v => decide (th.isValue v ∧ ∃ b, b ≠ th.noBallot ∧
    ∃ q, th.isQuorum q ∧ ∀ a, th.member a q → c.vote a b v) }
}

#refinement_goal ConsensusRefinement : TlaplusPaxosVoting => TlaplusPaxosConsensus

/-! ## Forward simulation -/

open TlaplusPaxosVoting

theorem ConsensusRefinement.forwardSimulation : ConsensusRefinement.ProofObligation := by
  intro hInv
  classical
  unfold ConsensusRefinement.Obligation ConsensusRefinement.BaselineInvariant at *
  intro value acceptor quorum ballot _ _ _ _ _ _ _ _
  constructor
  · intro th _
    trivial
  · intro th s ha hi
    veil_dsimp only [TlaplusPaxosConsensus.relationalTransitionSystem, relationalTransitionSystem] at hi ha ⊢
    veil_dsimp only [Init, TlaplusPaxosConsensus.Init, Assumptions] at hi ha ⊢
    simp only [nextSimp, substateSimp] at hi ha ⊢
    obtain ⟨_, hQA, _⟩ := ha
    subst hi
    unfold ConsensusRefinement.stateMap
    show ({ chosen := fun _ => false } : TlaplusPaxosConsensus.State (TlaplusPaxosConsensus.FieldAbstractType value)) = _
    congr 1
    funext v
    symm
    apply decide_eq_false
    rintro ⟨_, b, _, q, hq, hall⟩
    obtain ⟨a, ha1, _⟩ := hQA q q hq hq
    exact absurd (hall a ha1) Bool.false_ne_true
  · intro th s lbl post ha hr hs
    have hpost : (relationalTransitionSystem value acceptor quorum ballot).reachable th post :=
      Veil.RelationalTransitionSystem.reachable.step _ _ hr ⟨_, hs⟩
    have hValid := hInv _ _ _ _ th s hr
    simp only [Invariants] at hValid
    have hValid' := hInv _ _ _ _ th post hpost
    simp only [Invariants] at hValid'
    cases lbl with
    | IncreaseMaxBal a =>
      right
      veil_dsimp only [relationalTransitionSystem, Next, NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨_, x, _, _, rfl⟩ := hs
      rfl
    | VoteFor a v =>
      veil_dsimp only [relationalTransitionSystem, Next, NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨_, _, _, _, _, hCU⟩ := hValid
      obtain ⟨_, _, _, _, _, hCU'⟩ := hValid'
      change ∀ (V1 V2 : value) (B1 B2 : ballot) (Q1 Q2 : quorum), B1 ≠ th.noBallot → B2 ≠ th.noBallot → th.isQuorum Q1 = true → th.isQuorum Q2 = true → (∀ (A : acceptor), th.member A Q1 = true → s.vote A B1 V1 = true) → (∀ (A : acceptor), th.member A Q2 = true → s.vote A B2 V2 = true) → V1 = V2 at hCU
      change ∀ (V1 V2 : value) (B1 B2 : ballot) (Q1 Q2 : quorum), B1 ≠ th.noBallot → B2 ≠ th.noBallot → th.isQuorum Q1 = true → th.isQuorum Q2 = true → (∀ (A : acceptor), th.member A Q1 = true → post.vote A B1 V1 = true) → (∀ (A : acceptor), th.member A Q2 = true → post.vote A B2 V2 = true) → V1 = V2 at hCU'
      obtain ⟨_, _, b0, _, _, _, _, _, hpe⟩ := hs
      have hmono : ∀ a' b' v', s.vote a' b' v' = true → post.vote a' b' v' = true := by
        intro a' b' v' h
        subst hpe
        simp [h]
      unfold ConsensusRefinement.stateMap
      by_cases hex : ∃ u, (th.isValue u = true ∧ ∃ b, b ≠ th.noBallot ∧ ∃ q, th.isQuorum q = true ∧ ∀ (a : acceptor), th.member a q = true → post.vote a b u = true) ∧ ¬ (th.isValue u = true ∧ ∃ b, b ≠ th.noBallot ∧ ∃ q, th.isQuorum q = true ∧ ∀ (a : acceptor), th.member a q = true → s.vote a b u = true)
      · left
        obtain ⟨u, ⟨hu, bu, hbu, qu, hqu, hallu⟩, hnu⟩ := hex
        refine ⟨.Choose u, ?_⟩
        veil_dsimp only [TlaplusPaxosConsensus.relationalTransitionSystem, TlaplusPaxosConsensus.Next, TlaplusPaxosConsensus.NextTr]
        simp only [nextSimp, substateSimp]
        refine ⟨hu, ?_, ?_⟩
        · rintro w ⟨hw, bw, hbw, qw, hqw, hallw⟩
          have huw := hCU' u w bu bw qu qw hbu hbw hqu hqw hallu (fun a' ha' => hmono _ _ _ (hallw a' ha'))
          subst huw
          exact hnu ⟨hw, bw, hbw, qw, hqw, hallw⟩
        · congr 1
          funext w
          apply decide_eq_decide.mpr
          constructor
          · rintro rfl
            exact ⟨hu, bu, hbu, qu, hqu, hallu⟩
          · rintro ⟨hw, bw, hbw, qw, hqw, hallw⟩
            exact hCU' w u bw bu qw qu hbw hbu hqw hqu hallw hallu
      · right
        congr 1
        funext u
        apply decide_eq_decide.mpr
        constructor
        · rintro ⟨hv, b, hb, q, hq, hall⟩
          exact ⟨hv, b, hb, q, hq, fun a' ha' => hmono _ _ _ (hall a' ha')⟩
        · intro hp
          by_contra hn
          exact hex ⟨u, hp, hn⟩
    | stutter =>
      right
      veil_dsimp only [relationalTransitionSystem, Next, NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      subst hs
      rfl

/-- The concrete protocol simulates the target under the specified refinement map. -/
theorem ConsensusRefinement.refines : ConsensusRefinement.Obligation := by
  apply ConsensusRefinement.forwardSimulation
  unfold ConsensusRefinement.BaselineInvariant
  intros
  apply TlaplusPaxosVoting.HeadCorrect
  assumption

#chain_audit ConsensusRefinement.refines certificate TlaplusPaxosVoting
