import VeilRefinement.Goal
import results.«TLAPS-Bench».proofs.«paxos-chain».Original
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
# Paxos refines PaxosConsensus

The simulation uses the invariant already proved for the concrete protocol.
-/

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option veil.smt.trust false

/-! ## Abstract model -/

/-! The abstract Consensus initialization and Choose transition. -/
veil module PaxosConsensus

-- CONSTANTS Values
type value
immutable relation inValue : value → Bool

-- VARIABLES chosen
relation chosen : value → Bool

#gen_state

-- Init == chosen = {}
after_init {
  chosen V := false
}

-- Next == /\ chosen = {}
--         /\ \E v \in Values : chosen' = {v}
action Choose (v : value) {
  require inValue v
  require ∀ w, ¬ chosen w
  chosen V := V = v
}

set_option synthInstance.maxHeartbeats 0
#gen_spec

#register_module

end PaxosConsensus

/-! ## Refinement map -/

refinement_map PaxosRefinement {
  sorts value := value
  theory_map th => { inValue := th.inValue }
  state_map c => { chosen := fun v => decide (th.inValue v ∧ ∃ b q, th.inQuorum q ∧
    ∀ a, th.member a q → c.msg2b a b v) }
}

#refinement_goal PaxosRefinement : Paxos => PaxosConsensus

/-! ## Forward simulation -/

open Paxos

theorem PaxosRefinement.forwardSimulation : PaxosRefinement.ProofObligation := by
  intro hInv
  unfold PaxosRefinement.Obligation
  intro acceptor value quorum ballot _ _ _ _ _ _ _ _
  constructor
  · intros
    trivial
  · intro th s hA hi
    veil_dsimp only [relationalTransitionSystem, PaxosConsensus.relationalTransitionSystem] at hi hA ⊢
    simp only [nextSimp, substateSimp, actSimp] at hi ⊢
    subst hi
    simp only [PaxosRefinement.stateMap, instIsSubStateOfRefl.setIn_overwrite]
    simp only [Paxos.Assumptions] at hA
    have hQ : ∀ Q1 Q2 : quorum, th.inQuorum Q1 = true → th.inQuorum Q2 = true →
        ∃ a, th.member a Q1 = true ∧ th.member a Q2 = true := hA.2.2.2.2.2
    congr 1
    funext v
    symm
    rw [decide_eq_false_iff_not]
    rintro ⟨_, b, q, hq, hall⟩
    obtain ⟨a, ha, _⟩ := hQ q q hq hq
    exact absurd (hall a ha) (by simp)
  · intro th s lbl post hA hr hs
    have hrp : (relationalTransitionSystem acceptor value quorum ballot).reachable th post :=
      RelationalTransitionSystem.reachable.step s post hr ⟨lbl, hs⟩
    have hIp := hInv acceptor value quorum ballot th post hrp
    simp only [Paxos.Invariants] at hIp
    have hCp : ∀ V1 V2 : value, (th.inValue V1 = true ∧ th.inValue V2 = true ∧
        (∃ b Q, th.inQuorum Q = true ∧ ∀ a, th.member a Q = true → post.msg2b a b V1 = true) ∧
        (∃ b Q, th.inQuorum Q = true ∧ ∀ a, th.member a Q = true → post.msg2b a b V2 = true)) → V1 = V2 :=
      hIp.1
    have hmono : ∀ a b v, s.msg2b a b v = true → post.msg2b a b v = true := by
      cases lbl with
      | Phase1a b =>
        simp only [nextSimp, substateSimp] at hs
        obtain ⟨_, rfl⟩ := hs
        intro a b v h
        exact h
      | Phase1b a b =>
        simp only [nextSimp, substateSimp] at hs
        obtain ⟨_, _, _, rfl⟩ := hs
        intro a b v h
        exact h
      | Phase2a b v =>
        simp only [nextSimp, substateSimp] at hs
        obtain ⟨_, _, _, rfl⟩ := hs
        intro a b v h
        exact h
      | Phase2b a b v =>
        simp only [nextSimp, substateSimp] at hs
        obtain ⟨_, _, _, rfl⟩ := hs
        intro a' b' v' h
        simp [h]
    simp only [PaxosRefinement.stateMap, PaxosRefinement.theoryMap]
    by_cases hex : ∃ w, th.inValue w = true ∧ ∃ b q, th.inQuorum q = true ∧
        ∀ a, th.member a q = true → s.msg2b a b w = true
    · right
      obtain ⟨w, hwV, bw, qw, hqw, hw⟩ := hex
      congr 1
      funext x
      rw [decide_eq_decide]
      constructor
      · rintro ⟨hxV, bx, qx, hqx, hx⟩
        exact ⟨hxV, bx, qx, hqx, fun a ha => hmono a bx x (hx a ha)⟩
      · rintro ⟨hxV, bx, qx, hqx, hx⟩
        have hxw : x = w :=
          hCp x w ⟨hxV, hwV, ⟨bx, qx, hqx, hx⟩, ⟨bw, qw, hqw, fun a ha => hmono a bw w (hw a ha)⟩⟩
        subst hxw
        exact ⟨hwV, bw, qw, hqw, hw⟩
    · by_cases hex' : ∃ w, th.inValue w = true ∧ ∃ b q, th.inQuorum q = true ∧
          ∀ a, th.member a q = true → post.msg2b a b w = true
      · left
        obtain ⟨w, hwV, bw, qw, hqw, hw⟩ := hex'
        refine ⟨.Choose w, ?_⟩
        simp only [nextSimp, substateSimp]
        refine ⟨hwV, ?_, ?_⟩
        · intro u hu
          apply hex
          exact ⟨u, by simpa using hu⟩
        · congr 1
          funext x
          rw [decide_eq_decide]
          constructor
          · rintro rfl
            exact ⟨hwV, bw, qw, hqw, hw⟩
          · rintro ⟨hxV, bx, qx, hqx, hx⟩
            exact hCp x w ⟨hxV, hwV, ⟨bx, qx, hqx, hx⟩, ⟨bw, qw, hqw, hw⟩⟩
      · right
        congr 1
        funext x
        rw [decide_eq_decide]
        exact ⟨fun h => absurd ⟨x, h⟩ hex, fun h => absurd ⟨x, h⟩ hex'⟩

/-- The concrete protocol simulates the target under the specified refinement map. -/
theorem PaxosRefinement.refines : PaxosRefinement.Obligation := by
  apply PaxosRefinement.forwardSimulation
  unfold PaxosRefinement.BaselineInvariant
  intros
  apply Paxos.HeadCorrect
  assumption

#chain_audit PaxosRefinement.refines certificate Paxos
