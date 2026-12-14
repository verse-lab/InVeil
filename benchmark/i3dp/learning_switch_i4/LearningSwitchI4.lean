import VeilRefinement.Frontend

/-! Translation of the learning switch from the I4 benchmarks, `learning_switch_i4.tla` of
    Endive (will62794/endive, `benchmarks/`, commit 8b6f2abd1988eeb308f965813635e9871f253e2d).
    The source definitions are quoted above their translations. -/
veil module LearningSwitchI4Concrete

-- CONSTANT Packet
type packet
-- CONSTANT Node
type node

-- VARIABLE pending: a set of triples <<p, sw0, sw1>> in Packet \X Node \X Node.
relation pending : packet → node → node → Bool
-- VARIABLE src, dst: functions in [Packet -> Node], chosen by Init and never changed.
function src : packet → node
function dst : packet → node
-- VARIABLE link: a function in [Node -> Node], chosen by Init and never changed.
function link : node → node
-- VARIABLE route_dom: a set of pairs in Node \X Node.
relation route_dom : node → node → Bool
-- VARIABLE route_tc: a set of triples in Node \X Node \X Node.
relation route_tc : node → node → node → Bool

#gen_state

-- Init ==
--     /\ route_dom = {}
--     /\ route_tc = {<<n,x,y>> \in Node \X Node \X Node : x = y}
--     /\ pending = {}
--     /\ src \in [Packet -> Node]
--     /\ dst \in [Packet -> Node]
--     /\ link \in [Node -> Node]
--     \* No self-loops in links.
--     /\ \A x \in Node : link[x] # x
--     \* Symmetric links.
--     /\ \A x,y \in Node : (link[x] = y) => (link[y] = x)
after_init {
  route_dom N X := false
  route_tc N X Y := if X = Y then true else false
  pending P X Y := false
  src P := *
  dst P := *
  link N := *
  assume ∀ x, link x ≠ x
  assume ∀ x y, link x = y → link y = x
}

-- NewPacket(p) ==
--     /\ pending' = pending \cup {<<p,src[p],src[p]>>}
--     /\ UNCHANGED <<src,dst,link,route_dom,route_tc>>
action NewPacket (p : packet) {
  pending p (src p) (src p) := true
}

-- Flood(p,sw0,sw1,sw2) ==
--     /\ <<p,sw0,sw1>> \in pending
--     /\ <<dst[p],sw1>> \notin route_dom
--     /\ LET cond1 == (<<src[p],sw1>> \notin route_dom) /\ (src[p] # sw1)
--            cond2 == dst[p] # sw1 IN
--            /\ route_dom' = IF cond1 THEN route_dom \cup {<<src[p],sw1>>} ELSE route_dom
--            /\ route_tc' = IF cond1
--                 THEN ((route_tc \ ({src[p]} \X Node \X Node)) \cup
--                                {<<pa,x,y>> \in ({src[p]} \X Node \X Node) :
--                                     (\/ <<pa,x,y>> \in route_tc
--                                      \/ (<<pa,x,sw1>> \in route_tc /\ <<pa,sw0,y>> \in route_tc))})
--                 ELSE route_tc
--            /\ pending' = IF cond2
--                 THEN ((pending \ ({p} \X {sw1} \X Node)) \cup
--                             {<<pa,sw1a,y>> \in ({p} \X {sw1} \X Node) : link[sw1a]=y /\ y # sw0})
--                 ELSE pending
--     /\ UNCHANGED <<src,dst,link>>
-- `sw2` is a parameter of the source action that its body does not read; it is kept (as `_sw2`,
-- unused) so that the action has the source's parameters. The three updates read only the old state: `cond1` and
-- `cond2` are bound first, the `route_tc` update reads the old `route_tc` (a whole-relation
-- assignment evaluates its right-hand side on the state before it), and the `pending` update
-- reads `link`, which no action writes. In the set comprehensions `pa` ranges over {src[p]} and
-- `sw1a` over {sw1}.
action Flood (p : packet) (sw0 sw1 _sw2 : node) {
  require pending p sw0 sw1
  require ¬ route_dom (dst p) sw1
  let cond1 := ¬ route_dom (src p) sw1 ∧ src p ≠ sw1
  let cond2 := dst p ≠ sw1
  if cond1 then
    route_dom (src p) sw1 := true
    route_tc PA X Y :=
      if PA = src p then
        (if route_tc PA X Y ∨ (route_tc PA X sw1 ∧ route_tc PA sw0 Y) then true else false)
      else route_tc PA X Y
  if cond2 then
    pending PA SW1A Y :=
      if PA = p ∧ SW1A = sw1 then
        (if link SW1A = Y ∧ Y ≠ sw0 then true else false)
      else pending PA SW1A Y
}

-- Route(p,sw0,sw1,sw2) ==
--     /\ <<p,sw0,sw1>> \in pending
--     /\ <<dst[p],sw1>> \in route_dom
--     /\ <<dst[p],sw1,sw2>> \in route_tc
--     /\ sw1 # sw2
--     /\ \A z \in Node : (<<dst[p],sw1,z>> \in route_tc /\ sw1 # z) => (<<dst[p],sw2,z>> \in route_tc)
--     /\ LET cond1 == (<<src[p],sw1>> \notin route_dom) /\ (src[p] # sw1)
--            cond2 == dst[p] # sw1 IN
--             /\ route_dom' = IF cond1 THEN route_dom \cup {<<src[p],sw1>>} ELSE route_dom
--             /\ route_tc' = IF cond1
--                     THEN ((route_tc \ ({src[p]} \X Node \X Node)) \cup
--                                    {<<pa,x,y>> \in ({src[p]} \X Node \X Node) :
--                                         (\/ <<pa,x,y>> \in route_tc
--                                          \/ (<<pa, x, sw1>> \in route_tc /\ <<pa, sw0, y>> \in route_tc))})
--                     ELSE route_tc
--             /\ pending' = IF cond2 THEN pending \cup {<<p,sw1,sw2>>} ELSE pending
--     /\ UNCHANGED <<src,dst,link>>
action Route (p : packet) (sw0 sw1 sw2 : node) {
  require pending p sw0 sw1
  require route_dom (dst p) sw1
  require route_tc (dst p) sw1 sw2
  require sw1 ≠ sw2
  require ∀ z, (route_tc (dst p) sw1 z ∧ sw1 ≠ z) → route_tc (dst p) sw2 z
  let cond1 := ¬ route_dom (src p) sw1 ∧ src p ≠ sw1
  let cond2 := dst p ≠ sw1
  if cond1 then
    route_dom (src p) sw1 := true
    route_tc PA X Y :=
      if PA = src p then
        (if route_tc PA X Y ∨ (route_tc PA X sw1 ∧ route_tc PA sw0 Y) then true else false)
      else route_tc PA X Y
  if cond2 then
    pending p sw1 sw2 := true
}

-- Next ==
--     \/ \E p \in Packet : NewPacket(p)
--     \/ \E p \in Packet, sw0,sw1,sw2 \in Node : Flood(p,sw0,sw1,sw2)
--     \/ \E p \in Packet, sw0,sw1,sw2 \in Node : Route(p,sw0,sw1,sw2)

-- Safety ==
--     \A n,x,y,z \in Node :
--         /\ <<n,x,x>> \in route_tc
--         /\ (<<n,x,y>> \in route_tc /\ <<n,y,z>> \in route_tc) => <<n,x,z>> \in route_tc
--         /\ (<<n,x,y>> \in route_tc /\ <<n,y,x>> \in route_tc) => (x = y)
--         /\ <<n,x,y>> \in route_tc /\ <<n,x,z>> \in route_tc => (<<n,y,z>> \in route_tc \/ <<n,z,y>> \in route_tc)
-- In the last conjunct `=>` binds weaker than `/\`: (a /\ b) => (c \/ d).
safety [Safety] ∀ (n x y z : node),
  route_tc n x x ∧
  (route_tc n x y ∧ route_tc n y z → route_tc n x z) ∧
  (route_tc n x y ∧ route_tc n y x → x = y) ∧
  (route_tc n x y ∧ route_tc n x z → (route_tc n y z ∨ route_tc n z y))

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end LearningSwitchI4Concrete
