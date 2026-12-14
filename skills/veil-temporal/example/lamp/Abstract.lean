import VeilRefinement.Frontend

veil module Display
individual onBit : Bool
#gen_state
after_init { onBit := false }
action showLight { onBit := true }
#gen_spec
#register_module
end Display
