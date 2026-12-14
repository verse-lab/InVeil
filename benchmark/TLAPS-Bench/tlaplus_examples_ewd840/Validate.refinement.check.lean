import RefinementGoals

open Veil.ModelChecker.Refinement
open scoped Ewd840ProofConcrete Ewd840SyncTerminationDetectionConcrete

set_option refinement.requireExact true
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

refinement Ewd840TD :
    Ewd840ProofConcrete.Configured
      { node := Fin 3 } { Ewd840ProofConcrete.configuredTheory with } =>
    Ewd840SyncTerminationDetectionConcrete.Configured
      { node := Fin 3 } { Ewd840SyncTerminationDetectionConcrete.configuredTheory with } {
  state_map s => Ewd840Refinement.targetState Ewd840ProofConcrete.configuredTheory s
}

def detectorConfig : Config := {
  actionMap := [
    (`InitiateProbe, .actionOrStutter `DetectTermination),
    (`PassToken, .actionOrStutter `DetectTermination),
    (`SendMsg, .actionOrStutter `Wakeup),
    (`Deactivate, .action `Terminate)]
}

#check_refinement Ewd840TD detectorConfig
