import VeilRefinement.Frontend

veil module Agreement

individual leftVote : Bool
individual rightVote : Bool
individual coordinator : Bool
individual recorded : Bool
individual published : Bool

#gen_state

after_init {
  leftVote := false
  rightVote := false
  coordinator := false
  recorded := false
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
  recorded := true
}

action Publish {
  require coordinator
  published := true
}

invariant [decision_recorded] coordinator ↔ recorded
invariant [decision_has_votes] recorded → leftVote ∧ rightVote

safety [publish_after_decision] published → coordinator

-- INVEIL_INVARIANTS

#gen_spec

-- INVEIL_CHECK

#register_module

end Agreement
