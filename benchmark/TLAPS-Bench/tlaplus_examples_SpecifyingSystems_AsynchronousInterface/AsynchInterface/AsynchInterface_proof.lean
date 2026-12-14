import VeilRefinement.Frontend

/-! Translation of AsynchInterface_proof/AsynchInterface.tla
    (with AsynchInterface_proofDefs.tla and AsynchInterface_proof.tla). Target: `TypeCorrect == Spec => []TypeInvariant`. -/
veil module SpecifyingSystemsAsynchInterfaceConcrete

-- CONSTANT Data
type data

individual val : data
-- `rdy`, `ack` take part in `1 - x` arithmetic; `Int` keeps `\in {0, 1}` violable.
individual rdy : Int
individual ack : Int

#gen_state

-- Init == val \in Data /\ rdy \in {0, 1} /\ ack = rdy
after_init {
  val := *
  let ready : Bool ← pick
  rdy := if ready then (1 : Int) else (0 : Int)
  ack := rdy
}

-- Send == rdy = ack /\ val' \in Data /\ rdy' = 1 - rdy /\ UNCHANGED ack
action Send (d : data) {
  require rdy = ack
  val := d
  rdy := (1 : Int) - rdy
}

-- Rcv == rdy # ack /\ ack' = 1 - ack /\ UNCHANGED <<val, rdy>>
action Rcv {
  require rdy ≠ ack
  ack := (1 : Int) - ack
}

-- TypeInvariant == val \in Data /\ rdy \in {0, 1} /\ ack \in {0, 1}
-- `val \in Data` is the sort of `val`; the two ranges remain.
safety [TypeInvariant]
  (rdy = 0 ∨ rdy = 1) ∧ (ack = 0 ∨ ack = 1)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end SpecifyingSystemsAsynchInterfaceConcrete
