import VeilRefinement.Frontend

/-! Translation of mypyvy's `paxos_epr.pyv` (wilcoxjay/mypyvy `12a8f54`, `examples/pd/`): Paxos in
the style of *Paxos Made EPR* (Padon et al., OOPSLA 2017), with its `safety` property. The source is
`reference/paxos_epr.pyv`.

Each mypyvy declaration is quoted above its translation. Sorts, immutable symbols, axioms (as
`assumption`s), mutable relations and `init` carry over one to one. A transition is an action with
the same parameters; its guard conjuncts are `require`s, and each `new(R(..)) <-> R(..) | φ` update
is a pointwise write of `R` that sets it where `φ` holds. The transition `decide` is the action
`decide_value`: `decide` is Lean's decision function. -/
veil module PaxosEpr

-- sort node / sort value / sort quorum / sort round
type node
type value
type quorum
type round

-- immutable constant none: round
immutable individual none : round
-- immutable relation le(round, round) @no_minimize
immutable relation le : round → round → Bool
-- immutable relation member(node, quorum)
immutable relation member : node → quorum → Bool

-- mutable relation one_a(round)
relation one_a : round → Bool
-- mutable relation one_b(node, round)
relation one_b : node → round → Bool
-- mutable relation left_round(node, round)
relation left_round : node → round → Bool
-- mutable relation proposal(round, value)
relation proposal : round → value → Bool
-- mutable relation vote(node, round, value)
relation vote : node → round → value → Bool
-- mutable relation decision(round, value)
relation decision : round → value → Bool

#gen_state

-- # le is a total order
-- axiom le(X,X)
assumption [le_refl] ∀ (X : round), le X X
-- axiom le(X, Y) & le(Y, Z) -> le(X, Z)
assumption [le_trans] ∀ (X Y Z : round), le X Y ∧ le Y Z → le X Z
-- axiom le(X, Y) & le(Y, X) -> X = Y
assumption [le_antisymm] ∀ (X Y : round), le X Y ∧ le Y X → X = Y
-- axiom le(X, Y) | le(Y, X)
assumption [le_total] ∀ (X Y : round), le X Y ∨ le Y X
-- axiom forall Q1, Q2. exists N. member(N, Q1) & member(N, Q2)
assumption [quorum_intersection] ∀ (Q1 Q2 : quorum), ∃ N : node, member N Q1 ∧ member N Q2

-- init !one_a(R)
-- init !one_b(N, R)
-- init !left_round(N, R)
-- init !proposal(R, V)
-- init !vote(N, R, V)
-- init !decision(R, V)
after_init {
  one_a R := false
  one_b N R := false
  left_round N R := false
  proposal R V := false
  vote N R V := false
  decision R V := false
}

-- transition send_1a(r: round)
--   modifies one_a
--   r != none &
--   (forall R. new(one_a(R)) <-> one_a(R) | R = r)
action send_1a (r : round) {
  require r ≠ none
  one_a r := true
}

-- transition join_round(n: node, r: round)
--   modifies one_b, left_round
--   r != none &
--   one_a(r) &
--   !left_round(n, r) &
--   (forall N, R. new(one_b(N, R)) <-> one_b(N,R) | N = n & R = r) &
--   (forall N, R. new(left_round(N, R)) <-> left_round(N, R) | N = n & !le(r, R))
action join_round (n : node) (r : round) {
  require r ≠ none
  require one_a r
  require ¬ left_round n r
  one_b n r := true
  left_round n R := if left_round n R ∨ ¬ le r R then true else false
}

-- transition propose(r: round, q: quorum, maxr: round, v: value)
--   modifies proposal
--   r != none &
--   (forall V. !proposal(r, V)) &
--   (forall N. member(N, q) -> one_b(N, r)) &
--   ((maxr = none & forall N,MAXR,V. !(member(N, q) & !le(r,MAXR) & vote(N,MAXR,V))) |
--    (maxr != none &
--     (exists N. member(N, q) & !le(r,maxr) & vote(N,maxr,v)) &
--     (forall N,MAXR,V. (member(N, q) & !le(r,MAXR) & vote(N,MAXR,V)) -> le(MAXR,maxr)))) &
--   (forall R, V. new(proposal(R, V)) <-> proposal(R, V) | (R = r & V = v))
action propose (r : round) (q : quorum) (maxr : round) (v : value) {
  require r ≠ none
  require ∀ (V : value), ¬ proposal r V
  require ∀ (N : node), member N q → one_b N r
  require (maxr = none ∧
      ∀ (N : node) (MAXR : round) (V : value), ¬ (member N q ∧ ¬ le r MAXR ∧ vote N MAXR V)) ∨
    (maxr ≠ none ∧
      (∃ N : node, member N q ∧ ¬ le r maxr ∧ vote N maxr v) ∧
      (∀ (N : node) (MAXR : round) (V : value),
        (member N q ∧ ¬ le r MAXR ∧ vote N MAXR V) → le MAXR maxr))
  proposal r v := true
}

-- transition cast_vote(n: node, v: value, r: round)
--   modifies vote
--   r != none &
--   !left_round(n, r) &
--   proposal(r, v) &
--   (forall N, R, V. new(vote(N, R, V)) <-> vote(N, R, V) | N = n & R = r & V = v)
action cast_vote (n : node) (v : value) (r : round) {
  require r ≠ none
  require ¬ left_round n r
  require proposal r v
  vote n r v := true
}

-- transition decide(r: round, v: value, q: quorum)
--   modifies decision
--   r != none &
--   (forall N. member(N, q) -> vote(N, r, v)) &
--   (forall R, V. new(decision(R, V)) <-> decision(R, V) | R = r & V = v)
action decide_value (r : round) (v : value) (q : quorum) {
  require r ≠ none
  require ∀ (N : node), member N q → vote N r v
  decision r v := true
}

-- # safety property
-- safety decision(R1, V1) & decision(R2, V2) -> V1 = V2
safety [Safety] ∀ (R1 R2 : round) (V1 V2 : value), decision R1 V1 ∧ decision R2 V2 → V1 = V2

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end PaxosEpr
