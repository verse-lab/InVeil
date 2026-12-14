import VeilRefinement.Frontend

veil module Agreement

individual leftVote : Bool
individual rightVote : Bool
individual coordinator : Bool
individual published : Bool

#gen_state

after_init {
  leftVote := false
  rightVote := false
  coordinator := false
  published := false
}

action VoteLeft {
  leftVote := true
}

action VoteRight {
  rightVote := true
}

action Decide {
  require leftVote
  require rightVote
  require ¬ coordinator
  coordinator := true
}

action Publish {
  require coordinator
  published := true
}

safety [publish_after_decision] published → coordinator

-- INVEIL_INVARIANTS

#gen_spec

-- INVEIL_CHECK

#register_module

end Agreement
