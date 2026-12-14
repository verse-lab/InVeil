-- This profile checks the same projection as the temporal specification.
open Veil.ModelChecker.Refinement

refinement ParReachExample :
    MisraParReachConcrete.Configured { node := Fin 3, worker := Fin 2 } { MisraParReachConcrete.configuredTheory with }
    => MisraReachableConcrete.Configured { node := Fin 3 } { MisraReachableConcrete.configuredTheory with } {
  state_map state => MisraRefinement.projectState state
}

def parReachConfig : Config := {
  actionMap := [
    (`aSelect, .stutter),
    (`aDone, .actionOrStutter `aDone),
    (`b, .actionOrStutter `aStep),
    (`cAdd, .stutter),
    (`cDone, .stutter),
    (`stutter, .stutter)]
}

#check_refinement ParReachExample parReachConfig
