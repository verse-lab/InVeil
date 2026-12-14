import VeilRefinement.Frontend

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end HandshakeAlternate
