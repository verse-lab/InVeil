import VeilRefinement.Frontend

/-! The abstract Consensus initialization and Choose transition. -/
veil module PaxosConsensusConcrete

-- CONSTANTS Values
type value
immutable relation inValue : value → Bool

-- VARIABLES chosen
relation chosen : value → Bool

#gen_state

-- Init == chosen = {}
after_init {
  chosen V := false
}

-- Next == /\ chosen = {}
--         /\ \E v \in Values : chosen' = {v}
action Choose (v : value) {
  require inValue v
  require ∀ w, ¬ chosen w
  chosen V := V = v
}

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end PaxosConsensusConcrete
