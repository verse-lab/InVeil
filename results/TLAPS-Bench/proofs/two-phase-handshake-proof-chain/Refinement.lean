import VeilRefinement
import VeilChain
import ShrinkVCPremises
import VeilRefinement.Goal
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
# TwoPhaseHandshake refines HandshakeAlternate

The forward simulation is applied to the invariant on reachable states below.
-/

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option veil.smt.trust false

/-! ## Abstract model -/

veil module HandshakeAlternate

type payload
enum phase = {PhaseZero, PhaseOne}

immutable relation xInit : payload → Bool
immutable relation xAct : phase → payload → payload → Bool

individual v : phase
individual x : payload

#gen_state

after_init {
  let initial : payload :| xInit initial
  v := PhaseZero
  x := initial
}

action AlternateStep {
  let next : payload :| xAct v x next
  v := if v = PhaseZero then PhaseOne else PhaseZero
  x := next
}

action stutter { pure () }

set_option synthInstance.maxHeartbeats 0
#gen_spec

#register_module

end HandshakeAlternate

/-! ## Concrete model and invariants -/

veil module TwoPhaseHandshake

type payload
enum bit = {PhaseZero, PhaseOne}

immutable relation xInit : payload → Bool
immutable relation xAct : bit → payload → payload → Bool

individual p : bit
individual c : bit
individual x : payload

#gen_state

after_init {
  let initial : payload :| xInit initial
  p := PhaseZero
  c := PhaseZero
  x := initial
}

action ProducerStep {
  require p = c
  let next : payload :| xAct PhaseZero x next
  p := if p = PhaseZero then PhaseOne else PhaseZero
  x := next
}

action ConsumerStep {
  require p ≠ c
  let next : payload :| xAct PhaseOne x next
  c := if c = PhaseZero then PhaseOne else PhaseZero
  x := next
}

action stutter { pure () }

-- Baseline clauses for TwoPhaseHandshake.
-- The model declares no safety clause. All four (p, c) combinations are
-- reachable (00 -P-> 10 -C-> 11 -P-> 01 -C-> 00) and x is arbitrary up to
-- xInit/xAct, so the only reachable-state facts are the enum laws.
-- The forward simulation onto HandshakeAlternate holds from every state.
set_option synthInstance.maxHeartbeats 0
#gen_spec

#register_module

end TwoPhaseHandshake

/-! ## Refinement map -/

-- The two carriers each represent the same source set `{0, 1}`.
refinement_map Implementation {
  sorts payload := payload
  theory_map th => {
    xInit := th.xInit
    xAct := fun phase before after =>
      th.xAct
        (if phase = HandshakeAlternate.phase_EnumClass.PhaseZero then
          TwoPhaseHandshake.bit_EnumClass.PhaseZero
        else TwoPhaseHandshake.bit_EnumClass.PhaseOne)
        before after
  }
  state_map c => {
    v := if c.p = c.c then HandshakeAlternate.phase_EnumClass.PhaseZero
         else HandshakeAlternate.phase_EnumClass.PhaseOne
    x := c.x
  }
}

#refinement_goal Implementation : TwoPhaseHandshake => HandshakeAlternate

/-! ## Forward simulation -/

open TwoPhaseHandshake

theorem Implementation.forwardSimulation : Implementation.ProofObligation := by
  intro hInv
  intro payload bit _ _ _ _ _ phase _ _ _
  have hbit : (TwoPhaseHandshake.bit_EnumClass.PhaseOne : bit) ≠ TwoPhaseHandshake.bit_EnumClass.PhaseZero := by
    grind
  have hph : (HandshakeAlternate.phase_EnumClass.PhaseOne : phase) ≠ HandshakeAlternate.phase_EnumClass.PhaseZero := by
    grind
  have hcomp : ∀ b : bit, b = TwoPhaseHandshake.bit_EnumClass.PhaseZero ∨ b = TwoPhaseHandshake.bit_EnumClass.PhaseOne :=
    TwoPhaseHandshake.bit_EnumClass.complete
  constructor
  · intros; trivial
  · intro th s hA hi
    veil_dsimp only [TwoPhaseHandshake.relationalTransitionSystem, HandshakeAlternate.relationalTransitionSystem, TwoPhaseHandshake.Init, HandshakeAlternate.Init] at hi ⊢
    simp only [nextSimp, substateSimp] at hi ⊢
    obtain ⟨x0, hx0, rfl⟩ := hi
    refine ⟨x0, hx0, ?_⟩
    simp only [instIsSubStateOfRefl.setIn_overwrite]
    simp [Implementation.stateMap]
  · intro th s lbl post hA hr hs
    cases lbl with
    | ProducerStep =>
      left
      refine ⟨.AlternateStep, ?_⟩
      veil_dsimp only [TwoPhaseHandshake.relationalTransitionSystem, HandshakeAlternate.relationalTransitionSystem, TwoPhaseHandshake.Next, TwoPhaseHandshake.NextTr, HandshakeAlternate.Next, HandshakeAlternate.NextTr] at hs ⊢
      simp only [nextSimp, substateSimp] at hs ⊢
      obtain ⟨hpc, x0, hx0, rfl⟩ := hs
      refine ⟨x0, ?_, ?_⟩
      · simpa [Implementation.theoryMap, Implementation.stateMap, hpc] using hx0
      · simp [Implementation.stateMap, hpc]
        intro h
        exfalso
        by_cases hc : s.c = TwoPhaseHandshake.bit_EnumClass.PhaseZero
        · rw [if_pos hc] at h
          exact hbit (h.trans hc)
        · rw [if_neg hc] at h
          exact hc h.symm
    | ConsumerStep =>
      left
      refine ⟨.AlternateStep, ?_⟩
      veil_dsimp only [TwoPhaseHandshake.relationalTransitionSystem, HandshakeAlternate.relationalTransitionSystem, TwoPhaseHandshake.Next, TwoPhaseHandshake.NextTr, HandshakeAlternate.Next, HandshakeAlternate.NextTr] at hs ⊢
      simp only [nextSimp, substateSimp] at hs ⊢
      obtain ⟨hpc, x0, hx0, rfl⟩ := hs
      refine ⟨x0, ?_, ?_⟩
      · simp [Implementation.theoryMap, Implementation.stateMap, hpc]
        rw [if_neg hph]
        exact hx0
      · simp [Implementation.stateMap, hpc]
        rw [if_neg hph]
        have hflip : s.p = (if s.c = TwoPhaseHandshake.bit_EnumClass.PhaseZero then TwoPhaseHandshake.bit_EnumClass.PhaseOne else TwoPhaseHandshake.bit_EnumClass.PhaseZero) := by
          by_cases hc : s.c = TwoPhaseHandshake.bit_EnumClass.PhaseZero
          · rw [if_pos hc]
            rcases hcomp s.p with h2 | h2
            · exact absurd (h2.trans hc.symm) hpc
            · exact h2
          · rw [if_neg hc]
            rcases hcomp s.p with h2 | h2
            · exact h2
            · rcases hcomp s.c with h3 | h3
              · exact absurd h3 hc
              · exact absurd (h2.trans h3.symm) hpc
        simp [hflip]
    | stutter =>
      right
      veil_dsimp only [TwoPhaseHandshake.relationalTransitionSystem, TwoPhaseHandshake.Next, TwoPhaseHandshake.NextTr] at hs
      simp only [nextSimp, substateSimp] at hs
      subst hs
      rfl

/-- The concrete protocol simulates the target under the specified refinement map. -/
theorem Implementation.refines : Implementation.Obligation := by
  apply Implementation.forwardSimulation
  unfold Implementation.BaselineInvariant
  intros
  trivial

#chain_audit Implementation.refines
