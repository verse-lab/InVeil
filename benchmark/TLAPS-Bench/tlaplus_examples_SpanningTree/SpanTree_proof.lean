import VeilRefinement.Frontend

/-! Translation of `SpanTree_proof/SpanTree.tla` (with the
    `ConstantsAssumption` of `SpanTree_proofDefs.tla`) and its `TypeOK`,
    asserted as theorem `TypeCorrect` in `SpanTree_proof.tla`.

    `Edges` (a set of two-element subsets of `Nodes`) is the symmetric,
    irreflexive relation `edge`: `edge m n` iff `{m, n} \in Edges`.
    `dist` is `Int`-valued (upstream `EXTENDS Integers`), so `TypeOK`'s
    `dist \in [Nodes -> Nat]` stays a violable conjunct.
    `MaxCardinality >= Cardinality(Nodes)` constrains `MaxCardinality` only
    when `Nodes` is finite (upstream does not assume `IsFiniteSet(Nodes)`);
    it is stated with Skolem witnesses below. -/
veil module SpanTreeConcrete

type node

-- CONSTANTS Nodes, Edges, Root, MaxCardinality
immutable individual root : node
immutable relation edge : node → node → Bool
immutable individual maxCardinality : Int
-- Witnesses for `MaxCardinality >= Cardinality(Nodes)` (see the assumption
-- `max_cardinality_ge_card` below).
immutable function nodeShift : node → node
immutable individual nodeMissed : node
immutable function nodeIdx : node → Nat

function mom : node → node
function dist : node → Int

#gen_state

-- `{m, n} \in Edges` does not depend on the order of `m` and `n`.
assumption [edge_symmetric] ∀ m n, edge m n → edge n m
-- `Cardinality(e) = 2`: no edge `{n, n}`.
assumption [edge_irreflexive] ∀ n, ¬ edge n n
-- `MaxCardinality \in Nat`
assumption [max_cardinality_nat] maxCardinality ≥ (0 : Int)
-- `MaxCardinality >= Cardinality(Nodes)`. Upstream does not assume
-- `IsFiniteSet(Nodes)`, and `Cardinality` of an infinite set is unspecified,
-- so the conjunct says: if `Nodes` is finite, it has at most `MaxCardinality`
-- elements. Either disjunct below is a witness: the first, an injection of
-- `Nodes` into itself that misses `nodeMissed`, exists iff `Nodes` is
-- infinite; the second, an injection into `0 .. MaxCardinality-1`, exists
-- for a finite `Nodes` iff `Cardinality(Nodes) <= MaxCardinality`. The
-- witnesses are universally quantified theory constants, so this is that
-- implication with its existentials Skolemized.
assumption [max_cardinality_ge_card]
  ((∀ x y, nodeShift x = nodeShift y → x = y) ∧ (∀ x, nodeShift x ≠ nodeMissed)) ∨
  ((∀ x, (nodeIdx x : Int) < maxCardinality) ∧ (∀ x y, nodeIdx x = nodeIdx y → x = y))

-- Init: mom = [n \in Nodes |-> n],
--       dist = [n \in Nodes |-> IF n = Root THEN 0 ELSE MaxCardinality]
after_init {
  mom N := N
  dist N := if N = root then (0 : Int) else maxCardinality
}

-- Next (action `RelaxEdge`; Veil reserves `Next`) == \E n \in Nodes : \E m \in Nbrs(n) :
--   dist[m] < 1 + dist[n] /\ \E d \in (dist[m]+1) .. (dist[n]-1) : ...
-- `Nbrs(n) == {m \in Nodes : {m, n} \in Edges}`.
action RelaxEdge (n : node) (m : node) {
  require edge m n
  require dist m < (1 : Int) + dist n
  require ∃ d : Int, dist m + (1 : Int) ≤ d ∧ d ≤ dist n - (1 : Int)
  let d :| dist m + (1 : Int) ≤ d ∧ d ≤ dist n - (1 : Int)
  dist n := d
  mom n := m
}

-- TypeOK == mom \in [Nodes -> Nodes] /\ dist \in [Nodes -> Nat]
-- The first conjunct holds by sort.
safety [TypeOK]
  ∀ n, dist n ≥ (0 : Int)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end SpanTreeConcrete
