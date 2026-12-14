import VeilRefinement.Frontend

veil module Lamp
individual lit : Bool
individual sampled : Bool
#gen_state
after_init { lit := false; sampled := false }
action light { lit := true }
action sample { sampled := lit }
-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module
end Lamp
