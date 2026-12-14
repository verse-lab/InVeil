import VeilRefinement.Frontend

veil module RecordConcrete

type participant
type ballot

immutable relation Participant : participant → Bool
immutable function ballotValue : ballot → Int
immutable individual zeroBallot : ballot

function maxBalField : participant → participant → ballot
function maxVBalField : participant → participant → ballot

#gen_state

assumption [ballotNonnegative] ∀ b, 0 ≤ ballotValue b
assumption [ballotInjective] ∀ b c, ballotValue b = ballotValue c → b = c
assumption [ballotZero] ballotValue zeroBallot = 0
assumption [ballotRange] ∀ n : Int, 0 ≤ n → ∃ b, ballotValue b = n

after_init {
  maxBalField P Q := zeroBallot
  maxVBalField P Q := zeroBallot
}

action Prepare (p : participant) (b : ballot) {
  require Participant p
  require ballotValue (maxBalField p p) < ballotValue b
  maxBalField p p := b
}

action stutter {
  pure ()
}

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module
end RecordConcrete
