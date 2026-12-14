import VeilRefinement.Frontend

veil module Agreement

individual recorded : Bool
individual published : Bool

#gen_state

after_init {
  recorded := false
  published := false
}

action Decide {
  require ¬ recorded
  recorded := true
}

action Publish {
  require recorded
  published := true
}


safety [publish_after_decision] published → recorded

-- INVEIL_INVARIANTS

#gen_spec

-- INVEIL_CHECK

#register_module

end Agreement
