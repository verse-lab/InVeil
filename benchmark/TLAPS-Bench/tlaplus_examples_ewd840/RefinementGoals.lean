import EWD840_proof
import SyncTerminationDetection_proof
import TraceRefinement

namespace Ewd840Refinement

open TlapsBench
open scoped Ewd840ProofConcrete

abbrev SourceState (node : Type) :=
  Ewd840ProofConcrete.State
    (Ewd840ProofConcrete.FieldAbstractType node Ewd840ProofConcrete.colorT_IndT)

def targetState {node : Type} [DecidableEq node]
    (th : Ewd840ProofConcrete.Theory node Ewd840ProofConcrete.colorT_IndT)
    (s : SourceState node) :
    Ewd840SyncTerminationDetectionConcrete.State
      (Ewd840SyncTerminationDetectionConcrete.FieldAbstractType node) :=
  let first := th.nodeAt 0
  { active := s.active
    terminationDetected := decide (s.tpos = first) &&
      s.tcolor == .white && s.color first == .white && !s.active first }

/-- The source behavior must project to the instantiated detector's
    behavior, including the detector's weak fairness assumption. -/
def RefinesTD (node : Type) [Inhabited node] [DecidableEq node] : Prop :=
  let source := Ewd840ProofConcrete.relationalTransitionSystem node Ewd840ProofConcrete.colorT_IndT
  let target := Ewd840SyncTerminationDetectionConcrete.relationalTransitionSystem node
  let systemStep : Ewd840ProofConcrete.Label node Ewd840ProofConcrete.colorT_IndT → Prop
    | .InitiateProbe | .PassToken _ => True
    | _ => False
  ∀ th states,
    behavior source th states →
    weaklyFair (nonstutteringAction source th systemStep) states →
    let mapped := targetState th ∘ states
    let config : Ewd840SyncTerminationDetectionConcrete.Theory node :=
      { numNodes := th.numNodes, indexOf := th.indexOf, nodeAt := th.nodeAt }
    behavior target config mapped ∧
      weaklyFair (nonstutteringAction target config (· = .DetectTermination)) mapped

end Ewd840Refinement
