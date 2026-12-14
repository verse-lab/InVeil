import VeilRefinement.Frontend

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end TwoPhaseHandshake
