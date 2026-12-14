import VeilRefinement.Frontend

veil module Configured

immutable individual enabled : Bool
individual ready : Bool
#gen_state

assumption [enabledByConfiguration] enabled
after_init { ready := false }
action stay { pure () }

safety [staysDisabled] ¬ ready

-- INVEIL_INVARIANTS
#gen_spec

theorem_goal [ConfigurationEnabled] enabled

-- INVEIL_CHECK
#register_module
end Configured
