import VeilRefinement.Frontend

/-! Translation of the learning switch of Endive, `learning_switch.tla` (will62794/endive,
    `benchmarks/`, commit 8b6f2abd1988eeb308f965813635e9871f253e2d). The quoted source is in
    `reference/`. -/
veil module LearningSwitchConcrete

-- CONSTANT Node
type node

-- VARIABLE table: a set of triples <<t, n1, n2>> in Node \X Node \X Node.
relation table : node → node → node → Bool
-- VARIABLE pending: a set of 4-tuples <<ps, pd, sw0, sw1>> in Node \X Node \X Node \X Node.
relation pending : node → node → node → node → Bool

#gen_state

-- Init ==
--     /\ table = {<<t,n1,n2>> \in (Node \X Node \X Node) : n1 = n2}
--     /\ pending = {}
after_init {
  table T N1 N2 := if N1 = N2 then true else false
  pending PS PD SW0 SW1 := false
}

-- NewPacket(ps,pd) ==
--     /\ pending' = pending \cup {<<ps,pd,ps,ps>>}
--     /\ UNCHANGED table
action NewPacket (ps pd : node) {
  pending ps pd ps ps := true
}

-- Forward(ps,pd,sw0,sw1,nondet) ==
--     /\ <<ps,pd,sw0,sw1>> \in pending
--     \* Remove all elements whose first element is not 'nondet',
--     \* and also add elements for all d \in Node.
--     /\ pending' =
--         {<<psa,pda,sw1a,da>> \in pending : psa = nondet} \cup
--         {<<ps,pd,sw1,d>> : d \in Node}
--     /\ table' = IF ( (ps # sw1) /\ (\A w \in Node : w # sw1 => <<ps,sw1,w>> \notin table) )
--                 THEN  table \cup
--                       {<<px,n1,n2>> \in Node \X Node \X Node :
--                             /\ px = ps
--                             /\ (<<ps,n1,sw1>> \in table /\ <<ps,sw0,n2>> \in table) }
--                 ELSE table
-- Each update reads only the old state: the `table` condition is bound before either update,
-- `pending` is written from the old `pending` alone, and the whole-relation assignment of
-- `table` evaluates its right-hand side on the state before it.
action Forward (ps pd sw0 sw1 nondet : node) {
  require pending ps pd sw0 sw1
  let learn := ps ≠ sw1 ∧ ∀ w, w ≠ sw1 → ¬ table ps sw1 w
  pending PSA PDA SW1A DA :=
    if (pending PSA PDA SW1A DA ∧ PSA = nondet) ∨ (PSA = ps ∧ PDA = pd ∧ SW1A = sw1)
    then true else false
  if learn then
    table PX N1 N2 :=
      if table PX N1 N2 ∨ (PX = ps ∧ table ps N1 sw1 ∧ table ps sw0 N2) then true else false
}

-- Next ==
--     \/ \E ps,pd \in Node : NewPacket(ps,pd)
--     \/ \E ps,pd,sw0,sw1,nondet \in Node : Forward(ps,pd,sw0,sw1,nondet)

-- Safety ==
--     /\ \A t,x \in Node : <<t,x,x>> \in table
--     /\ \A t,x,y,z \in Node : (<<t,x,y>> \in table /\ <<t,y,z>> \in table) => (<<t,x,z>> \in table)
--     /\ \A t,x,y \in Node : (<<t,x,y>> \in table /\ <<t,y,x>> \in table) => (x = y)
--     /\ \A t,x,y,z \in Node : (<<t,x,y>> \in table /\ <<t,x,z>> \in table) => (<<t,y,z>> \in table \/ <<t,z,y>> \in table)
safety [Safety]
  (∀ (t x : node), table t x x) ∧
  (∀ (t x y z : node), table t x y ∧ table t y z → table t x z) ∧
  (∀ (t x y : node), table t x y ∧ table t y x → x = y) ∧
  (∀ (t x y z : node), table t x y ∧ table t x z → table t y z ∨ table t z y)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end LearningSwitchConcrete
