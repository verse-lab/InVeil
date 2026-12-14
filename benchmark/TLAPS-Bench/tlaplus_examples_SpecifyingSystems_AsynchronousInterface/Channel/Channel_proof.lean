import VeilRefinement.Frontend

/-! Translation of Channel_proof/Channel.tla
    (with Channel_proofDefs.tla and Channel_proof.tla). Target: `TypeCorrect == Spec => []TypeInvariant`.
    The record `chan` is split into its three fields. -/
veil module SpecifyingSystemsChannelConcrete

-- CONSTANT Data
type data

-- chan.val, chan.rdy, chan.ack
individual chanVal : data
individual chanRdy : Int
individual chanAck : Int

#gen_state

-- Init == TypeInvariant /\ chan.ack = chan.rdy
after_init {
  chanVal := *
  let ready : Bool ← pick
  chanRdy := if ready then (1 : Int) else (0 : Int)
  chanAck := chanRdy
}

-- Send(d) == chan.rdy = chan.ack /\ chan' = [chan EXCEPT !.val = d, !.rdy = 1 - @]
action Send (d : data) {
  require chanRdy = chanAck
  chanVal := d
  chanRdy := (1 : Int) - chanRdy
}

-- Rcv == chan.rdy # chan.ack /\ chan' = [chan EXCEPT !.ack = 1 - @]
action Rcv {
  require chanRdy ≠ chanAck
  chanAck := (1 : Int) - chanAck
}

-- TypeInvariant == chan \in [val : Data, rdy : {0, 1}, ack : {0, 1}]
-- The record shape and `val \in Data` are sort facts; the two ranges remain.
safety [TypeInvariant]
  (chanRdy = 0 ∨ chanRdy = 1) ∧ (chanAck = 0 ∨ chanAck = 1)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end SpecifyingSystemsChannelConcrete
