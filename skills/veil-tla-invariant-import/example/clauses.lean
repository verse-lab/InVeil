invariant [last_position_natural] 0 ≤ lastPosition

invariant [registered_seen]
  ∀ x : Bool, TLA.FinSet.mem x registered → seen journal x

invariant [chosen_position_lo]
  ∀ x : Bool, TLA.FinSet.mem x registered → seen journal x → 1 ≤ position journal x

invariant [chosen_position_hi]
  ∀ x : Bool, TLA.FinSet.mem x registered → seen journal x → position journal x ≤ TLA.TSeq.len journal
