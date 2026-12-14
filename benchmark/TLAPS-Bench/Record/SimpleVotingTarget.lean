import VeilRefinement.Frontend

veil module SimpleVotingTarget

type participant
type ballot

immutable relation Participant : participant → Bool
immutable function ballotValue : ballot → Int
immutable individual zeroBallot : ballot
function maxBal : participant → ballot

#gen_state

after_init {
  maxBal P := zeroBallot
}

action IncreaseMaxBal (p : participant) (b : ballot) {
  require Participant p
  require ballotValue (maxBal p) < ballotValue b
  maxBal p := b
}

#gen_spec
#register_module
end SimpleVotingTarget
