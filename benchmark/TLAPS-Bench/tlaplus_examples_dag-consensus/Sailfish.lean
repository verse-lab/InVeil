import VeilRefinement.TLA.FinSetOfTSet
import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSet

/-! Translation of `SailfishModel.tla`
    (with `Sailfish/BlockDag.tla`, `Sailfish/Digraph.tla`, `Sailfish/Utils.tla`)
    and the `TypeOK`, `Agreement` and `Liveness` targets of `SailfishDefs.tla`.

    * A vertex is `Genesis == <<>>` or `<<n, r>>`. The graph store
      represents the Genesis bit, the node-round vertices, and all four edge
      shapes by extensional membership. No action adds an edge from Genesis.
    * `log[n]` is a zero-indexed `List (Vertex node)`. The graph relations
      follow the two recursive equations for `OrderSet` and `Linearize`.
      Candidate vertex sets and fixed choices represent `CHOOSE`.
      Linearize selects a solution for the whole graph. Its lookup remains
      fixed when there is no solution.
    * `N` is the sort `node`; `allNodes` is the finite set of all of them
      (`NodesAreFinite`), `byz` is `F`. Sets of nodes are `TLA.FinSet`
      values; `IsQuorum`/`IsBlocking` are relations on them. Only `mem`
      and `diff` (law `nset_mem_diff`) are used; `\subseteq` is
      `∀ x, mem x S → mem x T`.
    * `R == 1..maxR` (`RoundsStartAtOne`); rounds are `Nat`. Each action
      that reads `r-1` or `r-2` has `r >= 2` (resp. `r > 2`), so `Nat`
      subtraction is exact there; `LeaderVertex(0) = LeaderVertex(-1) =
      Genesis`, so a truncated `r-2 = 0` is also exact. -/
set_option synthInstance.maxHeartbeats 80000

veil module DagConsensusSailfishConcrete

type node
type nset
type dagStore
type vertexSet
type linearTable
instantiate nSet : TLA.FinSet node nset
open TLA

/-! ### `Sailfish/BlockDag.tla`, `Sailfish/Digraph.tla`, `Sailfish/Utils.tla` -/

/-- A vertex: `Genesis == <<>>` or `<<n, r>>`. -/
@[veil_decl] inductive Vertex (nd : Type) where
  | genesis : Vertex nd
  | mk : nd → Nat → Vertex nd

/-! ### `SailfishModel.tla` -/

-- CONSTANTS N, F, R, IsQuorum(_), IsBlocking(_), Leader(_), GST
immutable individual nodeCount : Nat
immutable function nodeIndex : node → Nat
immutable individual allNodes : nset
immutable individual byz : nset
immutable individual maxR : Nat
immutable relation isQuorum : nset → Bool
immutable relation isBlocking : nset → Bool
immutable function leader : Nat → node
immutable individual gst : Nat

-- The graph is an extensional value. The executable instance stores only
-- the vertices and edges that are present.
immutable individual initialDag : dagStore
immutable relation hasGenesis : dagStore → Bool
immutable relation hasVertex : dagStore → node → Nat → Bool
immutable relation hasGenesisEdge : dagStore → node → Nat → Bool
immutable relation fromGenesis : dagStore → node → Nat → Bool
immutable relation genesisLoop : dagStore → Bool
immutable relation hasEdge : dagStore → node → Nat → node → Nat → Bool
immutable relation dagWellTyped : dagStore → Bool
immutable function startDag : dagStore → node → dagStore
immutable function advanceDag : dagStore → node → Nat → nset → dagStore
immutable relation vertexMem : Vertex node → vertexSet → Bool
immutable individual emptyVertices : vertexSet
immutable function insertVertex : vertexSet → Vertex node → vertexSet
immutable function removeVertex : vertexSet → Vertex node → vertexSet
immutable function chooseVertex : vertexSet → Vertex node
immutable function subdagVertices : dagStore → Vertex node → vertexSet
immutable relation useDescendantEquations : dagStore → Bool
immutable function descendantDomain : dagStore → Vertex node → vertexSet
immutable function childrenOfSet : dagStore → vertexSet → vertexSet
immutable function descendants : dagStore → vertexSet → vertexSet → vertexSet
immutable function previousRound : dagStore → Vertex node → Nat
immutable individual emptyMaximum : Nat
immutable function previousCandidates : dagStore → Vertex node → vertexSet
immutable function remainingVertices : dagStore → Vertex node → vertexSet
immutable relation orderGraph : vertexSet → List (Vertex node) → Bool
immutable relation linearGraph : dagStore → Vertex node → List (Vertex node) → Bool
immutable function orderValue : vertexSet → List (Vertex node)
immutable function linearAt : dagStore → linearTable → Vertex node → List (Vertex node)
immutable function chosenLinear : dagStore → linearTable
immutable function linearValue : dagStore → Vertex node → List (Vertex node)
individual graph : dagStore
-- round \in [N \ F -> Nat] (values outside N \ F are never read)
function roundOf : node → Nat
-- log \in [N \ F -> Seq(vertex)] (values outside N \ F are never read)
function logOf : node → List (Vertex node)

#gen_state
prove_on_instantiation { nset := Finset node }

-- The one law of TLA+'s finite sets the model uses: `S \ T`.
assumption [nset_mem_diff] ∀ (x : node) (a b : nset),
  FinSet.mem x (FinSet.diff a b) ↔ FinSet.mem x a ∧ ¬ FinSet.mem x b

-- NodesAreFinite: the node sort injects into a bounded interval.
assumption [NodeIndexBounded] ∀ n : node, nodeIndex n < nodeCount
assumption [NodeIndexInjective] ∀ n m : node, nodeIndex n = nodeIndex m → n = m
assumption [AllNodesContainsEveryNode] ∀ n : node, FinSet.mem n allNodes
-- ASSUME ByzantineNodesAreNodes: `byz` ranges over the `node` sort.
-- ASSUME RoundsStartAtOne == \E n \in R : R = 1..n
assumption [RoundsStartAtOne] maxR ≥ 1
-- ASSUME RoundLeadersAreNodes, GSTIsARoundNumber, BlockDag's
-- RoundsArePositiveIntegers and LeadersAreNodes: sort facts / implied.
-- ASSUME CorrectNodesFormQuorum == IsQuorum(N \ F)
assumption [CorrectNodesFormQuorum] isQuorum (FinSet.diff allNodes byz)
-- ASSUME QuorumsAreMonotone
assumption [QuorumsAreMonotone] ∀ q s : nset,
  (∀ x, FinSet.mem x q → FinSet.mem x s) → isQuorum q → isQuorum s
-- ASSUME QuorumMinusByzantineIsBlocking
assumption [QuorumMinusByzantineIsBlocking] ∀ q : nset,
  isQuorum q → isBlocking (FinSet.diff q byz)
-- ASSUME BlockingSetsIntersectQuorums
assumption [BlockingSetsIntersectQuorums] ∀ b q : nset,
  isBlocking b → isQuorum q → ∃ n, FinSet.mem n b ∧ FinSet.mem n q

assumption [dag_ext] ∀ (g h : dagStore),
  (hasGenesis g ↔ hasGenesis h) →
  (∀ n r, hasVertex g n r ↔ hasVertex h n r) →
  (∀ n r, hasGenesisEdge g n r ↔ hasGenesisEdge h n r) →
  (∀ n r, fromGenesis g n r ↔ fromGenesis h n r) →
  (genesisLoop g ↔ genesisLoop h) →
  (∀ n r m k, hasEdge g n r m k ↔ hasEdge h n r m k) →
  g = h
assumption [dag_initial] hasGenesis initialDag ∧
  (∀ n r, ¬ hasVertex initialDag n r ∧ ¬ hasGenesisEdge initialDag n r) ∧
  (∀ n r m k, ¬ hasEdge initialDag n r m k) ∧
  (∀ n r, ¬ fromGenesis initialDag n r) ∧ ¬ genesisLoop initialDag
assumption [dag_start_genesis] ∀ (g : dagStore) self, hasGenesis (startDag g self) ↔ hasGenesis g
assumption [dag_start_vertex] ∀ (g : dagStore) self n r,
  hasVertex (startDag g self) n r ↔ hasVertex g n r ∨ (n = self ∧ r = 1)
assumption [dag_start_edge] ∀ (g : dagStore) self n r,
  hasGenesisEdge (startDag g self) n r ↔ hasGenesisEdge g n r ∨ (n = self ∧ r = 1)
assumption [dag_start_other_edges] ∀ (g : dagStore) self n r m k,
  hasEdge (startDag g self) n r m k ↔ hasEdge g n r m k
assumption [dag_start_from_genesis] ∀ (g : dagStore) self,
  (∀ n r, fromGenesis (startDag g self) n r ↔ fromGenesis g n r) ∧
  (genesisLoop (startDag g self) ↔ genesisLoop g)
assumption [dag_advance_genesis] ∀ (g : dagStore) self r (d : nset),
  hasGenesis (advanceDag g self r d) ↔ hasGenesis g
assumption [dag_advance_vertex] ∀ (g : dagStore) self r (d : nset) n k,
  hasVertex (advanceDag g self r d) n k ↔ hasVertex g n k ∨ (n = self ∧ k = r)
assumption [dag_advance_genesis_edges] ∀ (g : dagStore) self r (d : nset) n k,
  hasGenesisEdge (advanceDag g self r d) n k ↔ hasGenesisEdge g n k
assumption [dag_advance_edge] ∀ (g : dagStore) self r (d : nset) n i m j,
  hasEdge (advanceDag g self r d) n i m j ↔
    hasEdge g n i m j ∨ (n = self ∧ i = r ∧ j = r - 1 ∧ FinSet.mem m d)

assumption [dag_advance_from_genesis] ∀ (g : dagStore) self r (d : nset),
  (∀ n k, fromGenesis (advanceDag g self r d) n k ↔ fromGenesis g n k) ∧
  (genesisLoop (advanceDag g self r d) ↔ genesisLoop g)

-- This definition lets execution inspect only the stored vertices and arcs.
-- It is equivalent to the source formula on every graph in the theory.
assumption [dag_type_encoding] ∀ (g : dagStore), dagWellTyped g ↔
  (∀ n r, hasVertex g n r →
     r ≠ 0 ∧
     (hasGenesis g ∧ hasGenesisEdge g n r → r = 1) ∧
     (∀ m k, hasVertex g m k ∧ hasEdge g n r m k → k + 1 = r)) ∧
  (∀ n r, hasGenesisEdge g n r → hasVertex g n r ∧ hasGenesis g) ∧
  (∀ n r m k, hasEdge g n r m k → hasVertex g n r ∧ hasVertex g m k) ∧
  (∀ n r, fromGenesis g n r → hasGenesis g ∧ hasVertex g n r) ∧
  (genesisLoop g → hasGenesis g)

theory ghost relation dagVertex (g : dagStore) (v : Vertex node) :=
  (v = Vertex.genesis ∧ hasGenesis g) ∨
    ∃ n r, v = Vertex.mk n r ∧ hasVertex g n r

theory ghost relation dagArc (g : dagStore) (v w : Vertex node) :=
  (v = Vertex.genesis ∧ ((w = Vertex.genesis ∧ genesisLoop g) ∨
    ∃ m k, w = Vertex.mk m k ∧ fromGenesis g m k)) ∨
  (∃ n r, v = Vertex.mk n r ∧
    ((w = Vertex.genesis ∧ hasGenesisEdge g n r) ∨
      ∃ m k, w = Vertex.mk m k ∧ hasEdge g n r m k))

theory ghost relation dagChildEdge (g : dagStore) (v w : Vertex node) :=
  dagVertex g w ∧ dagArc g v w

theory ghost relation hasRound (v : Vertex node) (r : Nat) :=
  (v = Vertex.genesis ∧ r = 0) ∨ ∃ n, v = Vertex.mk n r

theory ghost relation isLeaderVertex (v : Vertex node) :=
  v = Vertex.genesis ∨ ∃ r, r > 0 ∧ v = Vertex.mk (leader r) r

assumption [vertex_set_ext] ∀ (s t : vertexSet),
  (∀ x, vertexMem x s ↔ vertexMem x t) → s = t
assumption [vertex_empty] ∀ x, ¬ vertexMem x emptyVertices
assumption [vertex_insert] ∀ (s : vertexSet) x y,
  vertexMem x (insertVertex s y) ↔ vertexMem x s ∨ x = y
assumption [vertex_remove] ∀ (s : vertexSet) x y,
  vertexMem x (removeVertex s y) ↔ vertexMem x s ∧ x ≠ y
assumption [vertex_choice] ∀ (s : vertexSet),
  (∃ x, vertexMem x s) → vertexMem (chooseVertex s) s
-- The least solution is one possible interpretation, including on graphs
-- with a cycle. Other interpretations satisfy the source recursion below.
assumption [subdag_vertices] ∀ (g : dagStore) (v x : Vertex node),
  ¬ useDescendantEquations g →
  (vertexMem x (subdagVertices g v) ↔
    ∀ (s : vertexSet), vertexMem v s →
      (∀ p q, vertexMem p s → dagChildEdge g p q → vertexMem q s) →
      vertexMem x s)

theory ghost relation hasEarlierLeaderRound (g : dagStore) (v : Vertex node) (r : Nat) :=
  ∃ bound x, hasRound v bound ∧ r < bound ∧
    vertexMem x (subdagVertices g v) ∧ isLeaderVertex x ∧ hasRound x r

theory ghost relation greatestEarlier (g : dagStore) (v : Vertex node) (r : Nat) :=
  hasEarlierLeaderRound g v r ∧ ∀ k, hasEarlierLeaderRound g v k → k ≤ r

assumption [previous_round] ∀ (g : dagStore) (v : Vertex node),
  ((∃ r, greatestEarlier g v r) → greatestEarlier g v (previousRound g v)) ∧
  (¬ (∃ r, greatestEarlier g v r) → previousRound g v = emptyMaximum)
assumption [previous_candidates] ∀ (g : dagStore) (v x : Vertex node),
  vertexMem x (previousCandidates g v) ↔
    vertexMem x (subdagVertices g v) ∧
      isLeaderVertex x ∧ hasRound x (previousRound g v)

theory ghost function prevLeader (g : dagStore) (v : Vertex node) :=
  chooseVertex (previousCandidates g v)

assumption [remaining_vertices] ∀ (g : dagStore) (v x : Vertex node),
  vertexMem x (remainingVertices g v) ↔
    vertexMem x (subdagVertices g v) ∧
      ¬ vertexMem x (subdagVertices g (prevLeader g v)) ∧ x ≠ v

-- For a finite set the append equation determines OrderSet. Where no
-- finite list satisfies it, its represented lookup is fixed but arbitrary.
assumption [order_graph] ∀ (s : vertexSet) (q : List (Vertex node)),
  orderGraph s q ↔
    ((¬ ∃ x, vertexMem x s) ∧ q = []) ∨
    ((∃ x, vertexMem x s) ∧
      ∃ earlierLog, orderGraph (removeVertex s (chooseVertex s)) earlierLog ∧
        q = earlierLog ++ [chooseVertex s])

assumption [order_value] ∀ (s : vertexSet),
  (∃ q, orderGraph s q) → orderGraph s (orderValue s)

-- The source recurses on the whole vertex domain. A prior leader outside
-- that domain reads an unconstrained entry of the selected function.
theory ghost relation solvesLinear (g : dagStore) (f : linearTable) :=
  ∀ v, dagVertex g v →
    linearAt g f v = if v = Vertex.genesis then [] else
      linearAt g f (prevLeader g v) ++ orderValue (remainingVertices g v) ++ [v]

-- When all lookups have finite derivations, the table carrier includes
-- their simultaneous solution. A malformed graph can also have a solution
-- that relies on unconstrained application outside the vertex domain.
assumption [linear_graph] ∀ (g : dagStore) (v : Vertex node) (q : List (Vertex node)),
  linearGraph g v q ↔
    dagVertex g v ∧
      ((v = Vertex.genesis ∧ q = []) ∨
        (v ≠ Vertex.genesis ∧
          ∃ earlierLog middle, linearGraph g (prevLeader g v) earlierLog ∧
            orderGraph (remainingVertices g v) middle ∧ q = earlierLog ++ middle ++ [v]))

assumption [linear_total] ∀ (g : dagStore),
  (∀ v, dagVertex g v → ∃ q, linearGraph g v q) → ∃ f, solvesLinear g f

assumption [linear_select] ∀ (g : dagStore),
  (∃ f, solvesLinear g f) → solvesLinear g (chosenLinear g)

assumption [linear_read] ∀ (g : dagStore) (v : Vertex node),
  (∃ f, solvesLinear g f) → linearValue g v = linearAt g (chosenLinear g) v

-- Descendants uses all subsets of V ∪ {v} as its recursive function's
-- domain. Identical domains share one chosen solution on this graph.
assumption [descendant_domain] ∀ (g : dagStore) (v x : Vertex node),
  useDescendantEquations g →
  (vertexMem x (descendantDomain g v) ↔ dagVertex g x ∨ x = v)

assumption [descendant_children] ∀ (g : dagStore) (s : vertexSet) (x : Vertex node),
  useDescendantEquations g →
  (vertexMem x (childrenOfSet g s) ↔ ∃ p, vertexMem p s ∧ dagChildEdge g p x)

assumption [descendant_equation] ∀ (g : dagStore) (v : Vertex node) (s : vertexSet) (x : Vertex node),
  useDescendantEquations g →
  (∀ p, vertexMem p s → vertexMem p (descendantDomain g v)) →
  (vertexMem x (descendants g (descendantDomain g v) s) ↔
    ((∃ p, vertexMem p s) ∧
      (vertexMem x (childrenOfSet g s) ∨
        vertexMem x (descendants g (descendantDomain g v) (childrenOfSet g s)))))

assumption [descendant_read] ∀ (g : dagStore) (v x : Vertex node),
  useDescendantEquations g →
  (vertexMem x (subdagVertices g v) ↔
    x = v ∨ vertexMem x (descendants g (descendantDomain g v) (insertVertex emptyVertices v)))

ghost relation vsGenesis := hasGenesis graph
ghost relation vsNR (n : node) (r : Nat) := hasVertex graph n r
ghost relation esNG (n : node) (r : Nat) := hasGenesisEdge graph n r
ghost relation esNN (n : node) (r : Nat) (m : node) (k : Nat) := hasEdge graph n r m k

-- `LeaderVertex(k-1) \in Children(dag, <<n, k>>)`, for `k >= 1`.
ghost relation childLV (k : Nat) (n : node) :=
  (k = 1 ∧ vsGenesis ∧ esNG n k) ∨
  (k ≥ 2 ∧ vsNR (leader (k - 1)) (k - 1) ∧ esNN n k (leader (k - 1)) (k - 1))

-- `NoLeaderVoteQuorum(k, delivered, {})` where `delivered` is the set of
-- round-`k` vertices `{<<n, k>> : n \in d}`, `k >= 1`.
ghost relation noLeaderVoteQuorumDelivered (k : Nat) (d : nset) :=
  ∃ s : nset, (∀ n, FinSet.mem n s ↔ (FinSet.mem n d ∧ ¬ childLV k n)) ∧ isQuorum s

-- `NoLeaderVoteQuorum(r, {v \in vs : Round(v) = r}, {self})`, `r >= 2`.
ghost relation noLeaderVoteQuorumRound (r : Nat) (self : node) :=
  ∃ s : nset, (∀ n, FinSet.mem n s ↔ ((vsNR n r ∧ ¬ childLV r n) ∨ n = self)) ∧ isQuorum s

-- `IsQuorum({Node(pv) : pv \in votesForLeader})` with `votesForLeader ==
-- {pv \in deliveredVertices : <<pv, LeaderVertex(r-2)>> \in es}`, the
-- delivered vertices being `{<<n, r-1>> : n \in d}`, `r > 2` (so
-- `LeaderVertex(r-2) = <<Leader(r-2), r-2>>`). Read after the action's `es`
-- update, it is upstream's test on `es'`.
ghost relation leaderVoteQuorum (r : Nat) (d : nset) :=
  ∃ s : nset,
    (∀ n, FinSet.mem n s ↔
       (FinSet.mem n d ∧ esNN n (r - 1) (leader (r - 2)) (r - 2))) ∧
    isQuorum s

-- Init
after_init {
  graph := initialDag
  roundOf N := 0
  logOf N := []
}

/-! ### correctNode(self), `self \in N \ F` -/

-- `IF round[self] = 0 THEN ...` (`log' = log`)
action CorrectNodeStart (self : node) {
  require ¬ FinSet.mem self byz
  require roundOf self = 0
  roundOf self := 1
  graph := startDag graph self
}

-- `ELSE \E r \in {r \in R : r > round[self]} : \E deliveredVertices \in
-- SUBSET {v \in vs : Round(v) = r-1} : ...`. `round[self] >= 1` here, so
-- `r >= 2` and the delivered vertices are `<<n, r-1>>` for `n \in d`.
action CorrectNodeAdvance (self : node) {
  require ¬ FinSet.mem self byz
  require roundOf self ≠ 0
  let r : Nat :| 1 ≤ r ∧ r ≤ maxR ∧ r > roundOf self
  let d : nset :| ∀ n, FinSet.mem n d → vsNR n (r - 1)
  require isQuorum d
  require r ≥ gst → ∀ n, FinSet.mem n allNodes → ¬ FinSet.mem n byz → FinSet.mem n d
  require FinSet.mem (leader (r - 1)) d →
    (childLV (r - 1) (leader (r - 1)) ∨ noLeaderVoteQuorumDelivered (r - 1) d)
  require leader r = self →
    (FinSet.mem (leader (r - 1)) d ∨ noLeaderVoteQuorumRound r self)
  -- `dag == <<vs, es>>`, read before `vs`/`es` are updated (`Linearize`
  -- below takes the unprimed `dag`).
  let preDag := graph
  roundOf self := r
  graph := advanceDag graph self r d
  -- `IF r > 2 THEN LET votesForLeader == {pv \in deliveredVertices :
  -- <<pv, LeaderVertex(r-2)>> \in es'} IN IF IsQuorum({Node(pv) : ...})
  -- THEN log' = [log EXCEPT ![self] = Linearize(dag, LeaderVertex(r-2))]
  -- ELSE log' = log ELSE log' = log`. `leaderVoteQuorum` reads `esNN` after
  -- its update, i.e. as `es'`. `newLog` is `Linearize(dag, LeaderVertex(r-2))`
  -- when the recursive equation determines a value. The action retains
  -- the unspecified result where the recursive function has no represented solution.
  if r > 2 ∧ leaderVoteQuorum r d then
    let lv := Vertex.mk (leader (r - 2)) (r - 2)
    logOf self := linearValue preDag lv
}

/-! ### byzantineNode(self), `self \in F` -/

-- `\E r \in R : newV \notin vs /\ IF r = 1 THEN ...` (`UNCHANGED <<round, log>>`)
action ByzantineNodeFirst (self : node) {
  require FinSet.mem self byz
  require 1 ≤ maxR
  require ¬ vsNR self 1
  graph := startDag graph self
}

-- `... ELSE \E delivered \in SUBSET {v \in vs : Round(v) = r-1} : ...`
-- (`r >= 2`, so delivered vertices are `<<n, r-1>>` for `n \in d`).
action ByzantineNodeLater (self : node) {
  require FinSet.mem self byz
  let r : Nat :| 1 ≤ r ∧ r ≤ maxR ∧ r ≠ 1 ∧ ¬ vsNR self r
  let d : nset :| ∀ n, FinSet.mem n d → vsNR n (r - 1)
  require isQuorum d
  require leader r = self →
    (FinSet.mem (leader (r - 1)) d ∨ noLeaderVoteQuorumRound r self)
  graph := advanceDag graph self r d
}

-- `TypeOK`. `Node(v) \in N`, edges being pairs, and `round[n] \in Nat` are
-- sort facts; the remaining conjuncts are stated. For `v = <<n, r>>`,
-- `Round(c) = Round(v) - 1` is `r = 1` for `c = Genesis` and `k + 1 = r`
-- for `c = <<m, k>>`.
safety [TypeOK] dagWellTyped graph

-- `Agreement == \A n1,n2 \in N \ F : Compatible(log[n1], log[n2])`
safety [Agreement]
  ∀ n1 n2, ¬ FinSet.mem n1 byz → ¬ FinSet.mem n2 byz →
    ∀ i : Nat, i < (logOf n1).length → i < (logOf n2).length →
      (logOf n1)[i]? = (logOf n2)[i]?

-- `Liveness == \A r \in R : r >= GST /\ Leader(r) \notin F =>
--   \A n \in N \ F : round[n] >= r+2 =>
--     \E i \in DOMAIN log[n] : log[n][i] = LeaderVertex(r)`
-- Use zero-based list lookup and the positive-round branch of `LeaderVertex`.
safety [Liveness]
  ∀ r, 1 ≤ r → r ≤ maxR → r ≥ gst → ¬ FinSet.mem (leader r) byz →
    ∀ n, ¬ FinSet.mem n byz → roundOf n ≥ r + 2 →
      ∃ i : Nat, (logOf n)[i]? = some (Vertex.mk (leader r) r)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end DagConsensusSailfishConcrete
