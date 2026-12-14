import TwoPhaseHandshake
import Alternate
import TraceRefinement

namespace TwoPhaseHandshakeRefinement

open scoped TwoPhaseHandshake HandshakeAlternate

private abbrev ConcreteTheory (payload : Type) :=
  TwoPhaseHandshake.Theory payload TwoPhaseHandshake.bit_IndT

private abbrev AbstractTheory (payload : Type) :=
  HandshakeAlternate.Theory payload HandshakeAlternate.phase_IndT

private abbrev ConcreteState (payload : Type) :=
  TwoPhaseHandshake.State (TwoPhaseHandshake.FieldAbstractType payload TwoPhaseHandshake.bit_IndT)

private abbrev AbstractState (payload : Type) :=
  HandshakeAlternate.State (HandshakeAlternate.FieldAbstractType payload HandshakeAlternate.phase_IndT)

/-- Alternate receives the same higher-order input operators, with its bit
    argument translated back to the concrete bit representation. -/
def projectTheory {payload : Type} (th : ConcreteTheory payload) : AbstractTheory payload :=
  { xInit := th.xInit
    xAct := fun v x next => th.xAct
      (match v with | .PhaseZero => .PhaseZero | .PhaseOne => .PhaseOne) x next }

/-- For the bit carriers the source substitution `v <- (p+c)%2` is xor. -/
def projectState {payload : Type} (state : ConcreteState payload) : AbstractState payload :=
  { v := match state.p, state.c with
      | .PhaseZero, .PhaseZero | .PhaseOne, .PhaseOne => .PhaseZero
      | _, _ => .PhaseOne
    x := state.x }

/-- Both pinned wrappers assert this same refinement with abstract stuttering. -/
def Implementation (payload : Type) [Inhabited payload] : Prop :=
  let concrete := TwoPhaseHandshake.relationalTransitionSystem payload TwoPhaseHandshake.bit_IndT
  let abstract := HandshakeAlternate.relationalTransitionSystem payload HandshakeAlternate.phase_IndT
  ∀ th states, TlapsBench.behavior concrete th states →
    TlapsBench.behavior abstract (projectTheory th) (fun i => projectState (states i))

end TwoPhaseHandshakeRefinement
