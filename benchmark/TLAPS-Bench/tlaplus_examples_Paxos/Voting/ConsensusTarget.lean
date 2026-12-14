import VeilRefinement.Frontend

/-! The abstract Init and Next of the instantiated consensus specification. -/
veil module TlaplusPaxosConsensusConcrete

-- CONSTANT Value
type value
immutable relation isValue : value → Bool

-- VARIABLE chosen
relation chosen : value → Bool

#gen_state

-- Init == chosen = {}
after_init {
  chosen V := false
}

-- Next == /\ chosen = {}
--         /\ \E v \in Value : chosen' = {v}
action Choose (v : value) {
  require isValue v
  require ∀ w, ¬ chosen w
  chosen V := V = v
}

#gen_spec
#register_module

end TlaplusPaxosConsensusConcrete
