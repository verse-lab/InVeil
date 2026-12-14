import Mathlib.Util.TermReduce
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.MinMax
import Mathlib.Data.Set.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest
import VeilRefinement
import VeilRefinement.TLA.FinSetOfTSet
import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSet
import VeilChain
import ShrinkVCPremises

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

set_option synthInstance.maxHeartbeats 80000
veil module DagConsensusSailfish

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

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

-- lemma module VsetBasics
section
theorem vset_of_finset {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_vertex_empty : ∀ (x : Vertex node), th.vertexMem x th.emptyVertices = false)
    (h_vertex_insert : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.insertVertex s y) = true ↔ th.vertexMem x s = true ∨ x = y)
    (F : Finset (Vertex node)) : ∃ s : vertexSet, ∀ x, th.vertexMem x s = true ↔ x ∈ F := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨th.emptyVertices, fun x => by simp [h_vertex_empty]⟩
  | insert a F ha ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨th.insertVertex s a, fun x => ?_⟩
    rw [h_vertex_insert, hs]
    simp [Finset.mem_insert, or_comm]
end

-- lemma module QuorumFacts
section
theorem parents_exist {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable) (g : dagStore)
    (h_QuorumMinusByzantineIsBlocking : ∀ (q : Finset node), th.isQuorum q = true → th.isBlocking (q \ th.byz) = true)
    (h_BlockingSetsIntersectQuorums : ∀ (b q : Finset node), th.isBlocking b = true → th.isQuorum q = true → ∃ n ∈ b, n ∈ q)
    (h_parents_quorum : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true →
      2 ≤ R → ∃ s, th.isQuorum s = true ∧ ∀ M ∈ s, th.hasEdge g N R M (R - 1) = true) :
    ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 2 ≤ R → ∃ M, th.hasEdge g N R M (R - 1) = true := by
  intro N R hv hR
  obtain ⟨s, hs, hall⟩ := h_parents_quorum N R hv hR
  obtain ⟨n, _, hn⟩ := h_BlockingSetsIntersectQuorums _ s (h_QuorumMinusByzantineIsBlocking s hs) hs
  exact ⟨n, hall n hn⟩
end

-- lemma module PrefixCore
section
theorem prefix_core {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable) (g : dagStore)
    (h_QMB : ∀ (q : Finset node), th.isQuorum q = true → th.isBlocking (q \ th.byz) = true)
    (h_BSIQ : ∀ (b q : Finset node), th.isBlocking b = true → th.isQuorum q = true → ∃ n ∈ b, n ∈ q)
    (h_parents_quorum : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true →
      2 ≤ R → ∃ s, th.isQuorum s = true ∧ ∀ M ∈ s, th.hasEdge g N R M (R - 1) = true)
    (h_leader_rule : ∀ (R : ℕ), 2 ≤ R → th.hasVertex g (th.leader R) R = true →
        th.hasEdge g (th.leader R) R (th.leader (R - 1)) (R - 1) = true ∨
          ∃ s, th.isQuorum s = true ∧ ∀ N ∈ s, N = th.leader R ∨
            th.hasVertex g N R = true ∧ th.hasEdge g N R (th.leader (R - 1)) (R - 1) = false)
    (hE : ∀ (N : node) (R : ℕ) (M : node) (K : ℕ), th.hasEdge g N R M K = true →
      th.hasVertex g N R = true ∧ th.hasVertex g M K = true ∧ K + 1 = R)
    (h_self : ∀ (n : node) (r : ℕ), th.hasVertex g n r = true →
      th.vertexMem (Vertex.mk n r) (th.subdagVertices g (Vertex.mk n r)) = true)
    (h_edge : ∀ (n0 : node) (r0 : ℕ), th.hasVertex g n0 r0 = true → ∀ (n : node) (r : ℕ) (m : node) (k : ℕ),
      th.vertexMem (Vertex.mk n r) (th.subdagVertices g (Vertex.mk n0 r0)) = true →
      th.hasEdge g n r m k = true →
      th.vertexMem (Vertex.mk m k) (th.subdagVertices g (Vertex.mk n0 r0)) = true)
    (h_prev : ∀ (n : node) (r : ℕ), th.hasVertex g n r = true →
      (th.chooseVertex (th.previousCandidates g (Vertex.mk n r)) = Vertex.genesis ∨
        ∃ k, 0 < k ∧ k < r ∧
          th.chooseVertex (th.previousCandidates g (Vertex.mk n r)) = Vertex.mk (th.leader k) k ∧
          th.hasVertex g (th.leader k) k = true) ∧
      (∀ k, 0 < k → k < r →
        th.vertexMem (Vertex.mk (th.leader k) k) (th.subdagVertices g (Vertex.mk n r)) = true →
        ∃ k', k ≤ k' ∧ k' < r ∧
          th.chooseVertex (th.previousCandidates g (Vertex.mk n r)) = Vertex.mk (th.leader k') k'))
    (h_lin : ∀ (n : node) (r : ℕ), th.hasVertex g n r = true →
      th.linearValue g (Vertex.mk n r) =
        th.linearValue g (th.chooseVertex (th.previousCandidates g (Vertex.mk n r))) ++
          th.orderValue (th.remainingVertices g (Vertex.mk n r)) ++ [Vertex.mk n r]) :
    ∀ (x : Finset node) (K1 K2 : ℕ), 1 ≤ K1 → K1 ≤ K2 → th.isQuorum x = true →
      (∀ M ∈ x, th.hasEdge g M (K1 + 1) (th.leader K1) K1 = true) →
      th.hasVertex g (th.leader K2) K2 = true →
      ∃ T, th.linearValue g (Vertex.mk (th.leader K2) K2) =
        th.linearValue g (Vertex.mk (th.leader K1) K1) ++ T := by
  intro Q K1 K2 hK1 hK12 hQ hQe hv2
  have hP := parents_exist th g h_QMB h_BSIQ h_parents_quorum
  have hB : th.hasVertex g (th.leader (K1+1)) (K1+1) = true →
      th.hasEdge g (th.leader (K1+1)) (K1+1) (th.leader K1) K1 = true := by
    intro hvx
    rcases h_leader_rule (K1+1) (by omega) hvx with h | ⟨s, hs, hall⟩
    · simp only [Nat.add_sub_cancel] at h; exact h
    · obtain ⟨m, hm1, hm2⟩ := h_BSIQ _ s (h_QMB Q hQ) hs
      have hmQ : m ∈ Q := (Finset.mem_sdiff.mp hm1).1
      have e := hQe m hmQ
      rcases hall m hm2 with h | ⟨_, h⟩
      · subst h; exact e
      · simp only [Nat.add_sub_cancel] at h
        rw [e] at h
        exact absurd h (by simp)
  have hA : ∀ n0 r0, th.hasVertex g n0 r0 = true → ∀ d n, th.hasVertex g n (K1+2+d) = true →
      th.vertexMem (Vertex.mk n (K1+2+d)) (th.subdagVertices g (Vertex.mk n0 r0)) = true →
      th.vertexMem (Vertex.mk (th.leader K1) K1) (th.subdagVertices g (Vertex.mk n0 r0)) = true := by
    intro n0 r0 h0 d
    induction d with
    | zero =>
      intro n hn hmem
      obtain ⟨P, hP', hPe⟩ := h_parents_quorum n (K1+2+0) hn (by omega)
      obtain ⟨m, hm1, hm2⟩ := h_BSIQ _ P (h_QMB Q hQ) hP'
      have e1 := hPe m hm2
      have e : K1+2+0-1 = K1+1 := by omega
      rw [e] at e1
      have s1 := h_edge n0 r0 h0 _ _ _ _ hmem e1
      exact h_edge n0 r0 h0 _ _ _ _ s1 (hQe m (Finset.mem_sdiff.mp hm1).1)
    | succ d ih =>
      intro n hn hmem
      obtain ⟨M, hM⟩ := hP n (K1+2+(d+1)) hn (by omega)
      have e : K1+2+(d+1)-1 = K1+2+d := by omega
      rw [e] at hM
      have hMv := (hE _ _ _ _ hM).2.1
      exact ih M hMv (h_edge n0 r0 h0 _ _ _ _ hmem hM)
  have key : ∀ K2, K1 ≤ K2 → th.hasVertex g (th.leader K2) K2 = true →
      ∃ T, th.linearValue g (Vertex.mk (th.leader K2) K2) =
        th.linearValue g (Vertex.mk (th.leader K1) K1) ++ T := by
    intro K2
    induction K2 using Nat.strong_induction_on with
    | _ K2 ih =>
      intro h12 hv
      rcases Nat.eq_or_lt_of_le h12 with h | h
      · subst h; exact ⟨[], by simp⟩
      · have hmem : th.vertexMem (Vertex.mk (th.leader K1) K1)
            (th.subdagVertices g (Vertex.mk (th.leader K2) K2)) = true := by
          rcases (by omega : K2 = K1+1 ∨ K1+2 ≤ K2) with h2 | h2
          · subst h2
            exact h_edge _ _ hv _ _ _ _ (h_self _ _ hv) (hB hv)
          · obtain ⟨d, rfl⟩ : ∃ d, K2 = K1+2+d := ⟨K2-(K1+2), by omega⟩
            exact hA _ _ hv d _ hv (h_self _ _ hv)
        obtain ⟨hc1, hc2⟩ := h_prev _ _ hv
        obtain ⟨k', hk1, hk2, hk3⟩ := hc2 K1 (by omega) h hmem
        have hvk : th.hasVertex g (th.leader k') k' = true := by
          rcases hc1 with h | ⟨k, _, _, hk, hvk⟩
          · rw [hk3] at h; exact absurd h (by simp)
          · rw [hk3] at hk
            injection hk with h1 h2
            subst h2
            exact hvk
        obtain ⟨T', hT'⟩ := ih k' hk2 hk1 hvk
        refine ⟨T' ++ (th.orderValue (th.remainingVertices g (Vertex.mk (th.leader K2) K2)) ++
          [Vertex.mk (th.leader K2) K2]), ?_⟩
        rw [h_lin _ _ hv, hk3, hT']
        simp [List.append_assoc]
  exact key K2 hK12 hv2
end

-- lemma module LinCoreReach
section
theorem linCore_rtg_iff {α : Type} (r : α → α → Prop) (a b : α) :
    Relation.ReflTransGen r a b ↔ b = a ∨ Relation.TransGen r a b := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hbc ih =>
      rcases ih with rfl | h
      · exact Or.inr (Relation.TransGen.single hbc)
      · exact Or.inr (h.tail hbc)
  · rintro (rfl | h)
    · exact Relation.ReflTransGen.refl
    · induction h with
      | single hab => exact Relation.ReflTransGen.single hab
      | tail _ hbc ih => exact ih.tail hbc

theorem linCore_tg_head {α : Type} (r : α → α → Prop) (a c : α) (h : Relation.TransGen r a c) :
    ∃ b, r a b ∧ (c = b ∨ Relation.TransGen r b c) := by
  induction h with
  | single hab => exact ⟨_, hab, Or.inl rfl⟩
  | tail _ hbc ih =>
    obtain ⟨b, hb, hb2⟩ := ih
    rcases hb2 with rfl | h
    · exact ⟨_, hb, Or.inr (Relation.TransGen.single hbc)⟩
    · exact ⟨_, hb, Or.inr (h.tail hbc)⟩

theorem linCore_least_rtg {α σ : Type} (mem : α → σ → Prop) (A : α → Prop) (B : α → α → Prop)
    (U : Finset α) (hU : ∀ q, A q → q ∈ U)
    (hset : ∀ F : Finset α, ∃ s, ∀ x, mem x s ↔ x ∈ F) (v : α) (hv : v ∈ U) (x : α) :
    (∀ s, mem v s → (∀ p q, mem p s → A q → B p q → mem q s) → mem x s) ↔
      Relation.ReflTransGen (fun p q => A q ∧ B p q) v x := by
  classical
  constructor
  · intro H
    obtain ⟨s, hs⟩ := hset (U.filter (fun y => Relation.ReflTransGen (fun p q => A q ∧ B p q) v y))
    have hx := H s ((hs v).2 (Finset.mem_filter.2 ⟨hv, Relation.ReflTransGen.refl⟩)) (by
      intro p q hp hA hB
      obtain ⟨_, hpr⟩ := Finset.mem_filter.1 ((hs p).1 hp)
      exact (hs q).2 (Finset.mem_filter.2 ⟨hU q hA, hpr.tail ⟨hA, hB⟩⟩))
    exact (Finset.mem_filter.1 ((hs x).1 hx)).2
  · intro hr s hvs hcl
    induction hr with
    | refl => exact hvs
    | tail _ hbc ih => exact hcl _ _ ih hbc.1 hbc.2

theorem linCore_desc_tg {α σ : Type} (mem : α → σ → Prop) (E : α → α → Prop) (ht : α → ℕ)
    (hE : ∀ p q, E p q → ht q + 1 = ht p) (Dom : α → Prop) (hdom : ∀ p q, E p q → Dom q)
    (ch : σ → σ) (hch : ∀ S x, mem x (ch S) ↔ ∃ p, mem p S ∧ E p x)
    (desc : σ → σ)
    (heq : ∀ S x, (∀ p, mem p S → Dom p) →
      (mem x (desc S) ↔ (∃ p, mem p S) ∧ (mem x (ch S) ∨ mem x (desc (ch S))))) :
    ∀ (h : ℕ) (S : σ), (∀ p, mem p S → Dom p) → (∀ p, mem p S → ht p ≤ h) →
      ∀ x, (mem x (desc S) ↔ ∃ p, mem p S ∧ Relation.TransGen E p x) := by
  intro h
  induction h with
  | zero =>
    intro S hD hH x
    have hnoch : ∀ y, ¬ mem y (ch S) := by
      intro y hy
      obtain ⟨p, hp, hpy⟩ := (hch S y).1 hy
      have h1 := hE p y hpy
      have h2 := hH p hp
      omega
    constructor
    · intro hx
      obtain ⟨_, h1 | h1⟩ := (heq S x hD).1 hx
      · exact absurd h1 (hnoch x)
      · obtain ⟨⟨p, hp⟩, _⟩ := (heq (ch S) x (fun p hp => absurd hp (hnoch p))).1 h1
        exact absurd hp (hnoch p)
    · rintro ⟨p, hp, htg⟩
      obtain ⟨b, hb, _⟩ := linCore_tg_head E p x htg
      have h1 := hE p b hb
      have h2 := hH p hp
      omega
  | succ h ih =>
    intro S hD hH x
    have hchD : ∀ y, mem y (ch S) → Dom y := by
      intro y hy
      obtain ⟨p, _, hpy⟩ := (hch S y).1 hy
      exact hdom p y hpy
    have hchH : ∀ y, mem y (ch S) → ht y ≤ h := by
      intro y hy
      obtain ⟨p, hp, hpy⟩ := (hch S y).1 hy
      have h1 := hE p y hpy
      have h2 := hH p hp
      omega
    rw [heq S x hD, ih (ch S) hchD hchH x, hch S x]
    constructor
    · rintro ⟨_, ⟨p, hp, hpx⟩ | ⟨y, hy, hyx⟩⟩
      · exact ⟨p, hp, Relation.TransGen.single hpx⟩
      · obtain ⟨p, hp, hpy⟩ := (hch S y).1 hy
        exact ⟨p, hp, Relation.TransGen.head hpy hyx⟩
    · rintro ⟨p, hp, htg⟩
      refine ⟨⟨p, hp⟩, ?_⟩
      obtain ⟨b, hb, hrt⟩ := linCore_tg_head E p x htg
      rcases hrt with rfl | htg'
      · exact Or.inl ⟨p, hp, hb⟩
      · exact Or.inr ⟨b, (hch S b).2 ⟨p, hp, hb⟩, htg'⟩

theorem linCore_finite_universe {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable) (g : dagStore)
    (hVR : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 1 ≤ R ∧ R ≤ th.maxR)
    (h_AllNodesContainsEveryNode : ∀ (n : node), n ∈ th.allNodes) :
    ∃ U : Finset (Vertex node), ∀ q : Vertex node,
      (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) →
        q ∈ U := by
  classical
  refine ⟨insert Vertex.genesis
    ((th.allNodes ×ˢ Finset.range (th.maxR + 1)).image (fun p => Vertex.mk p.1 p.2)), ?_⟩
  rintro q (⟨rfl, _⟩ | ⟨n, r, rfl, hnr⟩)
  · exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_image.2
    refine ⟨(n, r), Finset.mem_product.2 ⟨h_AllNodesContainsEveryNode n, Finset.mem_range.2 ?_⟩, rfl⟩
    have := (hVR n r hnr).2
    omega

theorem linCore_edge_height {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable) (g : dagStore)
    (hFG : ∀ (N : node) (R : ℕ), th.fromGenesis g N R = false)
    (hGL : th.genesisLoop g = false)
    (hGE : ∀ (N : node) (R : ℕ), th.hasGenesisEdge g N R = true → R = 1 ∧ th.hasVertex g N R = true)
    (hE : ∀ (N : node) (R : ℕ) (M : node) (K : ℕ), th.hasEdge g N R M K = true →
      th.hasVertex g N R = true ∧ th.hasVertex g M K = true ∧ K + 1 = R)
    (ht : Vertex node → ℕ) (ht0 : ht Vertex.genesis = 0) (ht1 : ∀ n r, ht (Vertex.mk n r) = r)
    (p q : Vertex node)
    (hpq : (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
        (p = Vertex.genesis ∧
            (q = Vertex.genesis ∧ th.genesisLoop g = true ∨ ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
          ∃ n r, p = Vertex.mk n r ∧
            (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
              ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true))) :
    ht q + 1 = ht p := by
  obtain ⟨_, ⟨rfl, ⟨rfl, hl⟩ | ⟨m, k, rfl, hf⟩⟩ | ⟨n, r, rfl, ⟨rfl, hge⟩ | ⟨m, k, rfl, he⟩⟩⟩ := hpq
  · rw [hGL] at hl; exact absurd hl (by simp)
  · rw [hFG] at hf; exact absurd hf (by simp)
  · rw [ht0, ht1]; have := (hGE n r hge).1; omega
  · rw [ht1, ht1]; have := (hE n r m k he).2.2; omega

theorem subdag_char {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (g : dagStore)
    (hG : th.hasGenesis g = true)
    (hFG : ∀ (N : node) (R : ℕ), th.fromGenesis g N R = false)
    (hGL : th.genesisLoop g = false)
    (hVR : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 1 ≤ R ∧ R ≤ th.maxR)
    (hGE : ∀ (N : node) (R : ℕ), th.hasGenesisEdge g N R = true → R = 1 ∧ th.hasVertex g N R = true)
    (hR1 : ∀ (N : node), th.hasVertex g N 1 = true → th.hasGenesisEdge g N 1 = true)
    (hE : ∀ (N : node) (R : ℕ) (M : node) (K : ℕ), th.hasEdge g N R M K = true →
      th.hasVertex g N R = true ∧ th.hasVertex g M K = true ∧ K + 1 = R)
    (hP : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 2 ≤ R → ∃ M, th.hasEdge g N R M (R - 1) = true)
    (h_AllNodesContainsEveryNode : ∀ (n : node), n ∈ th.allNodes)
    (h_vertex_set_ext : ∀ (s t : vertexSet), (∀ (x : Vertex node), th.vertexMem x s = th.vertexMem x t) → s = t)
    (h_vertex_empty : ∀ (x : Vertex node), th.vertexMem x th.emptyVertices = false)
    (h_vertex_insert : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.insertVertex s y) = true ↔ th.vertexMem x s = true ∨ x = y)
    (h_vertex_remove : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.removeVertex s y) = true ↔ th.vertexMem x s = true ∧ ¬x = y)
    (h_vertex_choice : ∀ (s : vertexSet) (x : Vertex node),
      th.vertexMem x s = true → th.vertexMem (th.chooseVertex s) s = true)
    (h_subdag_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = false →
        (th.vertexMem x (th.subdagVertices g v) = true ↔
          ∀ (s : vertexSet),
            th.vertexMem v s = true →
              (∀ (p q : Vertex node),
                  th.vertexMem p s = true →
                    (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) →
                      (p = Vertex.genesis ∧
                            (q = Vertex.genesis ∧ th.genesisLoop g = true ∨
                              ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
                          ∃ n r,
                            p = Vertex.mk n r ∧
                              (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                                ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)) →
                        th.vertexMem q s = true) →
                th.vertexMem x s = true))
    (h_previous_round : ∀ (g : dagStore) (v : Vertex node),
      (∀ (x x_1 : ℕ),
          (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) →
            x < x_1 →
              ∀ (x_2 : Vertex node),
                th.vertexMem x_2 (th.subdagVertices g v) = true →
                  (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
                    (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
                      (∀ (k x_3 : ℕ),
                          (v = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, v = Vertex.mk n x_3) →
                            k < x_3 →
                              ∀ (x_4 : Vertex node),
                                th.vertexMem x_4 (th.subdagVertices g v) = true →
                                  (x_4 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_4 = Vertex.mk (th.leader r) r) →
                                    (x_4 = Vertex.genesis ∧ k = 0 ∨ ∃ n, x_4 = Vertex.mk n k) → k ≤ x) →
                        (∃ bound,
                            (v = Vertex.genesis ∧ bound = 0 ∨ ∃ n, v = Vertex.mk n bound) ∧
                              th.previousRound g v < bound ∧
                                ∃ x,
                                  th.vertexMem x (th.subdagVertices g v) = true ∧
                                    (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
                                      (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨
                                        ∃ n, x = Vertex.mk n (th.previousRound g v))) ∧
                          ∀ (k x : ℕ),
                            (v = Vertex.genesis ∧ x = 0 ∨ ∃ n, v = Vertex.mk n x) →
                              k < x →
                                ∀ (x : Vertex node),
                                  th.vertexMem x (th.subdagVertices g v) = true →
                                    (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) →
                                      (x = Vertex.genesis ∧ k = 0 ∨ ∃ n, x = Vertex.mk n k) → k ≤ th.previousRound g v) ∧
        ((∀ (x x_1 : ℕ),
            (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) →
              x < x_1 →
                ∀ (x_2 : Vertex node),
                  th.vertexMem x_2 (th.subdagVertices g v) = true →
                    (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
                      (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
                        ∃ x_3 x_4,
                          (v = Vertex.genesis ∧ x_4 = 0 ∨ ∃ n, v = Vertex.mk n x_4) ∧
                            x_3 < x_4 ∧
                              ∃ x_5,
                                th.vertexMem x_5 (th.subdagVertices g v) = true ∧
                                  (x_5 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_5 = Vertex.mk (th.leader r) r) ∧
                                    (x_5 = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, x_5 = Vertex.mk n x_3) ∧ x < x_3) →
          th.previousRound g v = th.emptyMaximum))
    (h_previous_candidates : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.previousCandidates g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
            (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨ ∃ n, x = Vertex.mk n (th.previousRound g v)))
    (h_remaining_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.remainingVertices g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          th.vertexMem x (th.subdagVertices g (th.chooseVertex (th.previousCandidates g v))) = false ∧ ¬x = v)
    (h_order_graph : ∀ (s : vertexSet) (q : List (Vertex node)),
      th.orderGraph s q = true ↔
        (∀ (x : Vertex node), th.vertexMem x s = false) ∧ q = [] ∨
          (∃ x, th.vertexMem x s = true) ∧
            ∃ earlierLog,
              th.orderGraph (th.removeVertex s (th.chooseVertex s)) earlierLog = true ∧
                q = earlierLog ++ [th.chooseVertex s])
    (h_order_value : ∀ (s : vertexSet) (x : List (Vertex node)), th.orderGraph s x = true → th.orderGraph s (th.orderValue s) = true)
    (h_linear_graph : ∀ (g : dagStore) (v : Vertex node) (q : List (Vertex node)),
      th.linearGraph g v q = true ↔
        (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
          (v = Vertex.genesis ∧ q = [] ∨
            ¬v = Vertex.genesis ∧
              ∃ earlierLog,
                th.linearGraph g (th.chooseVertex (th.previousCandidates g v)) earlierLog = true ∧
                  ∃ x, th.orderGraph (th.remainingVertices g v) x = true ∧ q = earlierLog ++ (x ++ [v])))
    (h_linear_total : ∀ (g : dagStore),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            ∃ q, th.linearGraph g v q = true) →
        ∃ f,
          ∀ (v : Vertex node),
            (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
              th.linearAt g f v =
                if v = Vertex.genesis then []
                else
                  th.linearAt g f (th.chooseVertex (th.previousCandidates g v)) ++
                    (th.orderValue (th.remainingVertices g v) ++ [v]))
    (h_linear_select : ∀ (g : dagStore) (x : linearTable),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g x v =
              if v = Vertex.genesis then []
              else
                th.linearAt g x (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v])) →
        ∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g (th.chosenLinear g) v =
              if v = Vertex.genesis then []
              else
                th.linearAt g (th.chosenLinear g) (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v]))
    (h_linear_read : ∀ (g : dagStore) (v : Vertex node) (x : linearTable),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g x v =
              if v = Vertex.genesis then []
              else
                th.linearAt g x (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v])) →
        th.linearValue g v = th.linearAt g (th.chosenLinear g) v)
    (h_descendant_domain : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.descendantDomain g v) = true ↔
          (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∨ x = v))
    (h_descendant_children : ∀ (g : dagStore) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.childrenOfSet g s) = true ↔
          ∃ p,
            th.vertexMem p s = true ∧
              (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
                (p = Vertex.genesis ∧
                    (x = Vertex.genesis ∧ th.genesisLoop g = true ∨
                      ∃ m k, x = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
                  ∃ n r,
                    p = Vertex.mk n r ∧
                      (x = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                        ∃ m k, x = Vertex.mk m k ∧ th.hasEdge g n r m k = true))))
    (h_descendant_equation : ∀ (g : dagStore) (v : Vertex node) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
        (∀ (p : Vertex node), th.vertexMem p s = true → th.vertexMem p (th.descendantDomain g v) = true) →
          (th.vertexMem x (th.descendants g (th.descendantDomain g v) s) = true ↔
            (∃ p, th.vertexMem p s = true) ∧
              (th.vertexMem x (th.childrenOfSet g s) = true ∨
                th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.childrenOfSet g s)) = true)))
    (h_descendant_read : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.subdagVertices g v) = true ↔
          x = v ∨ th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.insertVertex th.emptyVertices v)) = true))
    (v : Vertex node)
    (hv : v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true)
    (x : Vertex node) :
    th.vertexMem x (th.subdagVertices g v) = true ↔
      Relation.ReflTransGen (fun p q =>
        (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
        (p = Vertex.genesis ∧
            (q = Vertex.genesis ∧ th.genesisLoop g = true ∨ ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
          ∃ n r, p = Vertex.mk n r ∧
            (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
              ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true))) v x := by
  cases hm : th.useDescendantEquations g
  · obtain ⟨U, hU⟩ := linCore_finite_universe th g hVR h_AllNodesContainsEveryNode
    rw [h_subdag_vertices g v x hm]
    exact linCore_least_rtg (fun x s => th.vertexMem x s = true)
      (fun q => q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true)
      (fun p q => p = Vertex.genesis ∧
            (q = Vertex.genesis ∧ th.genesisLoop g = true ∨ ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
          ∃ n r, p = Vertex.mk n r ∧
            (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
              ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true))
      U hU (vset_of_finset th h_vertex_empty h_vertex_insert) v (hU v hv) x
  · rw [h_descendant_read g v x hm, linCore_rtg_iff]
    have hS : ∀ p, th.vertexMem p (th.insertVertex th.emptyVertices v) = true ↔ p = v := by
      intro p
      rw [h_vertex_insert, h_vertex_empty]
      simp
    have key := linCore_desc_tg (fun x s => th.vertexMem x s = true)
      (fun p q =>
        (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
        (p = Vertex.genesis ∧
            (q = Vertex.genesis ∧ th.genesisLoop g = true ∨ ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
          ∃ n r, p = Vertex.mk n r ∧
            (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
              ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)))
      (fun w => @Vertex.rec node (fun _ => ℕ) 0 (fun _ r => r) w)
      (fun p q hpq => linCore_edge_height th g hFG hGL hGE hE
        (fun w => @Vertex.rec node (fun _ => ℕ) 0 (fun _ r => r) w) rfl (fun _ _ => rfl) p q hpq)
      (fun p => th.vertexMem p (th.descendantDomain g v) = true)
      (fun p q hpq => (h_descendant_domain g v q hm).2 (Or.inl hpq.1))
      (th.childrenOfSet g) (fun S x => h_descendant_children g S x hm)
      (th.descendants g (th.descendantDomain g v))
      (fun S x hS => h_descendant_equation g v S x hm hS)
      (@Vertex.rec node (fun _ => ℕ) 0 (fun _ r => r) v)
      (th.insertVertex th.emptyVertices v)
      (by
        intro p hp
        obtain rfl := (hS p).1 hp
        exact (h_descendant_domain g p p hm).2 (Or.inr rfl))
      (by
        intro p hp
        obtain rfl := (hS p).1 hp
        exact le_refl _)
      x
    constructor
    · rintro (rfl | hx)
      · exact Or.inl rfl
      · right
        obtain ⟨p, hp, htg⟩ := key.1 hx
        obtain rfl := (hS p).1 hp
        exact htg
    · rintro (rfl | htg)
      · exact Or.inl rfl
      · exact Or.inr (key.2 ⟨v, (hS v).2 rfl, htg⟩)
end

-- lemma module LinStableCore
section
theorem linstable_bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem linstable_rtg_congr {α : Type} (R R' : α → α → Prop) (Old : α → Prop)
    (hstep : ∀ p q, Old p → R' p q → R p q ∧ Old q)
    (hmono : ∀ p q, R p q → R' p q) (v : α) (hv : Old v) (x : α) :
    Relation.ReflTransGen R' v x ↔ Relation.ReflTransGen R v x := by
  constructor
  · intro h
    have key : Relation.ReflTransGen R v x ∧ Old x := by
      induction h with
      | refl => exact ⟨Relation.ReflTransGen.refl, hv⟩
      | tail _ hbc ih =>
        exact ⟨ih.1.tail (hstep _ _ ih.2 hbc).1, (hstep _ _ ih.2 hbc).2⟩
    exact key.1
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail (hmono _ _ hbc)

theorem linstable_subdag_congr {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_vertex_set_ext : ∀ (s t : vertexSet), (∀ (x : Vertex node), th.vertexMem x s = th.vertexMem x t) → s = t)
    (g g' : dagStore) (R R' : Vertex node → Vertex node → Prop) (Old : Vertex node → Prop)
    (hc : ∀ v, Old v → ∀ x, th.vertexMem x (th.subdagVertices g v) = true ↔ Relation.ReflTransGen R v x)
    (hc' : ∀ v, Old v → ∀ x, th.vertexMem x (th.subdagVertices g' v) = true ↔ Relation.ReflTransGen R' v x)
    (hstep : ∀ p q, Old p → R' p q → R p q ∧ Old q) (hmono : ∀ p q, R p q → R' p q)
    (v : Vertex node) (hv : Old v) :
    th.subdagVertices g' v = th.subdagVertices g v := by
  apply h_vertex_set_ext
  intro x
  apply linstable_bool_ext
  rw [hc' v hv x, hc v hv x]
  exact linstable_rtg_congr R R' Old hstep hmono v hv x

theorem linstable_prevRound_congr {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_previous_round : ∀ (g : dagStore) (v : Vertex node),
    (∀ (x x_1 : ℕ),
        (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) →
          x < x_1 →
            ∀ (x_2 : Vertex node),
              th.vertexMem x_2 (th.subdagVertices g v) = true →
                (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
                  (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
                    (∀ (k x_3 : ℕ),
                        (v = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, v = Vertex.mk n x_3) →
                          k < x_3 →
                            ∀ (x_4 : Vertex node),
                              th.vertexMem x_4 (th.subdagVertices g v) = true →
                                (x_4 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_4 = Vertex.mk (th.leader r) r) →
                                  (x_4 = Vertex.genesis ∧ k = 0 ∨ ∃ n, x_4 = Vertex.mk n k) → k ≤ x) →
                      (∃ bound,
                          (v = Vertex.genesis ∧ bound = 0 ∨ ∃ n, v = Vertex.mk n bound) ∧
                            th.previousRound g v < bound ∧
                              ∃ x,
                                th.vertexMem x (th.subdagVertices g v) = true ∧
                                  (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
                                    (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨
                                      ∃ n, x = Vertex.mk n (th.previousRound g v))) ∧
                        ∀ (k x : ℕ),
                          (v = Vertex.genesis ∧ x = 0 ∨ ∃ n, v = Vertex.mk n x) →
                            k < x →
                              ∀ (x : Vertex node),
                                th.vertexMem x (th.subdagVertices g v) = true →
                                  (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) →
                                    (x = Vertex.genesis ∧ k = 0 ∨ ∃ n, x = Vertex.mk n k) → k ≤ th.previousRound g v) ∧
      ((∀ (x x_1 : ℕ),
          (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) →
            x < x_1 →
              ∀ (x_2 : Vertex node),
                th.vertexMem x_2 (th.subdagVertices g v) = true →
                  (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
                    (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
                      ∃ x_3 x_4,
                        (v = Vertex.genesis ∧ x_4 = 0 ∨ ∃ n, v = Vertex.mk n x_4) ∧
                          x_3 < x_4 ∧
                            ∃ x_5,
                              th.vertexMem x_5 (th.subdagVertices g v) = true ∧
                                (x_5 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_5 = Vertex.mk (th.leader r) r) ∧
                                  (x_5 = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, x_5 = Vertex.mk n x_3) ∧ x < x_3) →
        th.previousRound g v = th.emptyMaximum))
    (g g' : dagStore) (v : Vertex node)
    (hs : th.subdagVertices g' v = th.subdagVertices g v) :
    th.previousRound g' v = th.previousRound g v := by
  have h1 := h_previous_round g v
  have h2 := h_previous_round g' v
  rw [hs] at h2
  rcases h1 with ⟨h1a, h1b⟩
  rcases h2 with ⟨h2a, h2b⟩
  by_contra hne
  by_cases hPe : th.previousRound g v = th.emptyMaximum
  · have hN := mt h2b (by omega)
    push_neg at hN
    obtain ⟨x, x1, hx1, hlt, x2, hm, hl, hr, hno⟩ := hN
    obtain ⟨⟨b, hb, hPb, y, hy, hyl, hyr⟩, hP⟩ := h1a x x1 hx1 hlt x2 hm hl hr hno
    obtain ⟨⟨b', hb', hPb', y', hy', hyl', hyr'⟩, hP'⟩ := h2a x x1 hx1 hlt x2 hm hl hr hno
    have e1 := hP _ b' hb' hPb' y' hy' hyl' hyr'
    have e2 := hP' _ b hb hPb y hy hyl hyr
    omega
  · have hN := mt h1b hPe
    push_neg at hN
    obtain ⟨x, x1, hx1, hlt, x2, hm, hl, hr, hno⟩ := hN
    obtain ⟨⟨b, hb, hPb, y, hy, hyl, hyr⟩, hP⟩ := h1a x x1 hx1 hlt x2 hm hl hr hno
    obtain ⟨⟨b', hb', hPb', y', hy', hyl', hyr'⟩, hP'⟩ := h2a x x1 hx1 hlt x2 hm hl hr hno
    have e1 := hP _ b' hb' hPb' y' hy' hyl' hyr'
    have e2 := hP' _ b hb hPb y hy hyl hyr
    omega

theorem linstable_prevCand_congr {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_vertex_set_ext : ∀ (s t : vertexSet), (∀ (x : Vertex node), th.vertexMem x s = th.vertexMem x t) → s = t)
    (h_previous_candidates : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.previousCandidates g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
            (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨ ∃ n, x = Vertex.mk n (th.previousRound g v)))
    (g g' : dagStore) (v : Vertex node)
    (hs : th.subdagVertices g' v = th.subdagVertices g v)
    (hr : th.previousRound g' v = th.previousRound g v) :
    th.previousCandidates g' v = th.previousCandidates g v := by
  apply h_vertex_set_ext
  intro x
  apply linstable_bool_ext
  rw [h_previous_candidates, h_previous_candidates, hs, hr]

theorem linstable_remaining_congr {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_vertex_set_ext : ∀ (s t : vertexSet), (∀ (x : Vertex node), th.vertexMem x s = th.vertexMem x t) → s = t)
    (h_remaining_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.remainingVertices g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          th.vertexMem x (th.subdagVertices g (th.chooseVertex (th.previousCandidates g v))) = false ∧ ¬x = v)
    (g g' : dagStore) (v : Vertex node)
    (hs : th.subdagVertices g' v = th.subdagVertices g v)
    (hpc : th.previousCandidates g' v = th.previousCandidates g v)
    (hsp : th.subdagVertices g' (th.chooseVertex (th.previousCandidates g v)) =
      th.subdagVertices g (th.chooseVertex (th.previousCandidates g v))) :
    th.remainingVertices g' v = th.remainingVertices g v := by
  apply h_vertex_set_ext
  intro x
  apply linstable_bool_ext
  rw [h_remaining_vertices, h_remaining_vertices, hs, hpc, hsp]
end

-- lemma module LinStableInd
section
theorem linstable_lin_congr {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_vertex_set_ext : ∀ (s t : vertexSet), (∀ (x : Vertex node), th.vertexMem x s = th.vertexMem x t) → s = t)
    (h_previous_candidates : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.previousCandidates g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
            (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨ ∃ n, x = Vertex.mk n (th.previousRound g v)))
    (h_remaining_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.remainingVertices g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          th.vertexMem x (th.subdagVertices g (th.chooseVertex (th.previousCandidates g v))) = false ∧ ¬x = v)
    (g g' : dagStore)
    (hold : ∀ n k, th.hasVertex g n k = true → th.hasVertex g' n k = true)
    (hsub : ∀ n k, th.hasVertex g n k = true →
      th.subdagVertices g' (Vertex.mk n k) = th.subdagVertices g (Vertex.mk n k))
    (hsubG : th.subdagVertices g' Vertex.genesis = th.subdagVertices g Vertex.genesis)
    (hpr : ∀ n k, th.hasVertex g n k = true →
      th.previousRound g' (Vertex.mk n k) = th.previousRound g (Vertex.mk n k))
    (heq : ∀ n r, th.hasVertex g n r = true →
      th.linearValue g (Vertex.mk n r) =
        th.linearValue g (th.chooseVertex (th.previousCandidates g (Vertex.mk n r))) ++
          (th.orderValue (th.remainingVertices g (Vertex.mk n r)) ++ [Vertex.mk n r]))
    (heq' : ∀ n r, th.hasVertex g' n r = true →
      th.linearValue g' (Vertex.mk n r) =
        th.linearValue g' (th.chooseVertex (th.previousCandidates g' (Vertex.mk n r))) ++
          (th.orderValue (th.remainingVertices g' (Vertex.mk n r)) ++ [Vertex.mk n r]))
    (hgen : th.linearValue g Vertex.genesis = [])
    (hgen' : th.linearValue g' Vertex.genesis = [])
    (hpl : ∀ n r, th.hasVertex g n r = true →
      th.chooseVertex (th.previousCandidates g (Vertex.mk n r)) = Vertex.genesis ∨
        ∃ k, 0 < k ∧ k < r ∧
          th.chooseVertex (th.previousCandidates g (Vertex.mk n r)) = Vertex.mk (th.leader k) k ∧
          th.hasVertex g (th.leader k) k = true)
    (k : ℕ) : ∀ n, th.hasVertex g n k = true →
      th.linearValue g' (Vertex.mk n k) = th.linearValue g (Vertex.mk n k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n hv
    have hs := hsub n k hv
    have hpc := linstable_prevCand_congr th h_vertex_set_ext h_previous_candidates g g' (Vertex.mk n k) hs
      (hpr n k hv)
    have hsp : th.subdagVertices g' (th.chooseVertex (th.previousCandidates g (Vertex.mk n k))) =
        th.subdagVertices g (th.chooseVertex (th.previousCandidates g (Vertex.mk n k))) := by
      rcases hpl n k hv with h | ⟨j, _, _, hc, hvj⟩
      · rw [h]; exact hsubG
      · rw [hc]; exact hsub _ _ hvj
    have hrem := linstable_remaining_congr th h_vertex_set_ext h_remaining_vertices g g' (Vertex.mk n k) hs hpc hsp
    rw [heq' n k (hold n k hv), heq n k hv, hpc, hrem]
    congr 1
    rcases hpl n k hv with h | ⟨j, _, hjk, hc, hvj⟩
    · rw [h, hgen, hgen']
    · rw [hc]; exact ih j hjk _ hvj
end

-- lemma module LinCoreSub
section
theorem linCore_genesis_reach {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (g : dagStore)
    (hG : th.hasGenesis g = true)
    (hVR : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 1 ≤ R ∧ R ≤ th.maxR)
    (hR1 : ∀ (N : node), th.hasVertex g N 1 = true → th.hasGenesisEdge g N 1 = true)
    (hE : ∀ (N : node) (R : ℕ) (M : node) (K : ℕ), th.hasEdge g N R M K = true →
      th.hasVertex g N R = true ∧ th.hasVertex g M K = true ∧ K + 1 = R)
    (hP : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 2 ≤ R → ∃ M, th.hasEdge g N R M (R - 1) = true) :
    ∀ (r : ℕ) (n : node), th.hasVertex g n r = true →
      Relation.ReflTransGen (fun p q =>
        (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
        (p = Vertex.genesis ∧
            (q = Vertex.genesis ∧ th.genesisLoop g = true ∨ ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
          ∃ n r, p = Vertex.mk n r ∧
            (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
              ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true))) (Vertex.mk n r) Vertex.genesis := by
  intro r
  refine Nat.strong_induction_on r ?_
  intro r ih n hv
  by_cases h1 : r = 1
  · subst h1
    exact Relation.ReflTransGen.single ⟨Or.inl ⟨rfl, hG⟩, Or.inr ⟨n, 1, rfl, Or.inl ⟨rfl, hR1 n hv⟩⟩⟩
  · have h2 : 2 ≤ r := by have := (hVR n r hv).1; omega
    obtain ⟨M, hM⟩ := hP n r hv h2
    have hMv := (hE n r M (r - 1) hM).2.1
    exact Relation.ReflTransGen.head
      ⟨Or.inr ⟨M, r - 1, rfl, hMv⟩, Or.inr ⟨n, r, rfl, Or.inr ⟨M, r - 1, rfl, hM⟩⟩⟩
      (ih (r - 1) (by omega) M hMv)

theorem subdag_self {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (g : dagStore)
    (hG : th.hasGenesis g = true)
    (hFG : ∀ (N : node) (R : ℕ), th.fromGenesis g N R = false)
    (hGL : th.genesisLoop g = false)
    (hVR : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 1 ≤ R ∧ R ≤ th.maxR)
    (hGE : ∀ (N : node) (R : ℕ), th.hasGenesisEdge g N R = true → R = 1 ∧ th.hasVertex g N R = true)
    (hR1 : ∀ (N : node), th.hasVertex g N 1 = true → th.hasGenesisEdge g N 1 = true)
    (hE : ∀ (N : node) (R : ℕ) (M : node) (K : ℕ), th.hasEdge g N R M K = true →
      th.hasVertex g N R = true ∧ th.hasVertex g M K = true ∧ K + 1 = R)
    (hP : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 2 ≤ R → ∃ M, th.hasEdge g N R M (R - 1) = true)
    (h_AllNodesContainsEveryNode : ∀ (n : node), n ∈ th.allNodes)
    (h_vertex_set_ext : ∀ (s t : vertexSet), (∀ (x : Vertex node), th.vertexMem x s = th.vertexMem x t) → s = t)
    (h_vertex_empty : ∀ (x : Vertex node), th.vertexMem x th.emptyVertices = false)
    (h_vertex_insert : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.insertVertex s y) = true ↔ th.vertexMem x s = true ∨ x = y)
    (h_vertex_remove : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.removeVertex s y) = true ↔ th.vertexMem x s = true ∧ ¬x = y)
    (h_vertex_choice : ∀ (s : vertexSet) (x : Vertex node),
      th.vertexMem x s = true → th.vertexMem (th.chooseVertex s) s = true)
    (h_subdag_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = false →
        (th.vertexMem x (th.subdagVertices g v) = true ↔
          ∀ (s : vertexSet),
            th.vertexMem v s = true →
              (∀ (p q : Vertex node),
                  th.vertexMem p s = true →
                    (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) →
                      (p = Vertex.genesis ∧
                            (q = Vertex.genesis ∧ th.genesisLoop g = true ∨
                              ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
                          ∃ n r,
                            p = Vertex.mk n r ∧
                              (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                                ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)) →
                        th.vertexMem q s = true) →
                th.vertexMem x s = true))
    (h_previous_round : ∀ (g : dagStore) (v : Vertex node),
      (∀ (x x_1 : ℕ),
          (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) →
            x < x_1 →
              ∀ (x_2 : Vertex node),
                th.vertexMem x_2 (th.subdagVertices g v) = true →
                  (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
                    (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
                      (∀ (k x_3 : ℕ),
                          (v = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, v = Vertex.mk n x_3) →
                            k < x_3 →
                              ∀ (x_4 : Vertex node),
                                th.vertexMem x_4 (th.subdagVertices g v) = true →
                                  (x_4 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_4 = Vertex.mk (th.leader r) r) →
                                    (x_4 = Vertex.genesis ∧ k = 0 ∨ ∃ n, x_4 = Vertex.mk n k) → k ≤ x) →
                        (∃ bound,
                            (v = Vertex.genesis ∧ bound = 0 ∨ ∃ n, v = Vertex.mk n bound) ∧
                              th.previousRound g v < bound ∧
                                ∃ x,
                                  th.vertexMem x (th.subdagVertices g v) = true ∧
                                    (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
                                      (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨
                                        ∃ n, x = Vertex.mk n (th.previousRound g v))) ∧
                          ∀ (k x : ℕ),
                            (v = Vertex.genesis ∧ x = 0 ∨ ∃ n, v = Vertex.mk n x) →
                              k < x →
                                ∀ (x : Vertex node),
                                  th.vertexMem x (th.subdagVertices g v) = true →
                                    (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) →
                                      (x = Vertex.genesis ∧ k = 0 ∨ ∃ n, x = Vertex.mk n k) → k ≤ th.previousRound g v) ∧
        ((∀ (x x_1 : ℕ),
            (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) →
              x < x_1 →
                ∀ (x_2 : Vertex node),
                  th.vertexMem x_2 (th.subdagVertices g v) = true →
                    (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
                      (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
                        ∃ x_3 x_4,
                          (v = Vertex.genesis ∧ x_4 = 0 ∨ ∃ n, v = Vertex.mk n x_4) ∧
                            x_3 < x_4 ∧
                              ∃ x_5,
                                th.vertexMem x_5 (th.subdagVertices g v) = true ∧
                                  (x_5 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_5 = Vertex.mk (th.leader r) r) ∧
                                    (x_5 = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, x_5 = Vertex.mk n x_3) ∧ x < x_3) →
          th.previousRound g v = th.emptyMaximum))
    (h_previous_candidates : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.previousCandidates g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
            (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨ ∃ n, x = Vertex.mk n (th.previousRound g v)))
    (h_remaining_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.remainingVertices g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          th.vertexMem x (th.subdagVertices g (th.chooseVertex (th.previousCandidates g v))) = false ∧ ¬x = v)
    (h_order_graph : ∀ (s : vertexSet) (q : List (Vertex node)),
      th.orderGraph s q = true ↔
        (∀ (x : Vertex node), th.vertexMem x s = false) ∧ q = [] ∨
          (∃ x, th.vertexMem x s = true) ∧
            ∃ earlierLog,
              th.orderGraph (th.removeVertex s (th.chooseVertex s)) earlierLog = true ∧
                q = earlierLog ++ [th.chooseVertex s])
    (h_order_value : ∀ (s : vertexSet) (x : List (Vertex node)), th.orderGraph s x = true → th.orderGraph s (th.orderValue s) = true)
    (h_linear_graph : ∀ (g : dagStore) (v : Vertex node) (q : List (Vertex node)),
      th.linearGraph g v q = true ↔
        (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
          (v = Vertex.genesis ∧ q = [] ∨
            ¬v = Vertex.genesis ∧
              ∃ earlierLog,
                th.linearGraph g (th.chooseVertex (th.previousCandidates g v)) earlierLog = true ∧
                  ∃ x, th.orderGraph (th.remainingVertices g v) x = true ∧ q = earlierLog ++ (x ++ [v])))
    (h_linear_total : ∀ (g : dagStore),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            ∃ q, th.linearGraph g v q = true) →
        ∃ f,
          ∀ (v : Vertex node),
            (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
              th.linearAt g f v =
                if v = Vertex.genesis then []
                else
                  th.linearAt g f (th.chooseVertex (th.previousCandidates g v)) ++
                    (th.orderValue (th.remainingVertices g v) ++ [v]))
    (h_linear_select : ∀ (g : dagStore) (x : linearTable),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g x v =
              if v = Vertex.genesis then []
              else
                th.linearAt g x (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v])) →
        ∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g (th.chosenLinear g) v =
              if v = Vertex.genesis then []
              else
                th.linearAt g (th.chosenLinear g) (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v]))
    (h_linear_read : ∀ (g : dagStore) (v : Vertex node) (x : linearTable),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g x v =
              if v = Vertex.genesis then []
              else
                th.linearAt g x (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v])) →
        th.linearValue g v = th.linearAt g (th.chosenLinear g) v)
    (h_descendant_domain : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.descendantDomain g v) = true ↔
          (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∨ x = v))
    (h_descendant_children : ∀ (g : dagStore) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.childrenOfSet g s) = true ↔
          ∃ p,
            th.vertexMem p s = true ∧
              (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
                (p = Vertex.genesis ∧
                    (x = Vertex.genesis ∧ th.genesisLoop g = true ∨
                      ∃ m k, x = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
                  ∃ n r,
                    p = Vertex.mk n r ∧
                      (x = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                        ∃ m k, x = Vertex.mk m k ∧ th.hasEdge g n r m k = true))))
    (h_descendant_equation : ∀ (g : dagStore) (v : Vertex node) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
        (∀ (p : Vertex node), th.vertexMem p s = true → th.vertexMem p (th.descendantDomain g v) = true) →
          (th.vertexMem x (th.descendants g (th.descendantDomain g v) s) = true ↔
            (∃ p, th.vertexMem p s = true) ∧
              (th.vertexMem x (th.childrenOfSet g s) = true ∨
                th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.childrenOfSet g s)) = true)))
    (h_descendant_read : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.subdagVertices g v) = true ↔
          x = v ∨ th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.insertVertex th.emptyVertices v)) = true))
    (n : node) (r : ℕ)
    (hv : th.hasVertex g n r = true) :
    th.vertexMem (Vertex.mk n r) (th.subdagVertices g (Vertex.mk n r)) = true :=
  (subdag_char th g hG hFG hGL hVR hGE hR1 hE hP h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty
    h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates
    h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read
    h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read
    (Vertex.mk n r) (Or.inr ⟨n, r, rfl, hv⟩) (Vertex.mk n r)).2 Relation.ReflTransGen.refl

theorem subdag_edge {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (g : dagStore)
    (hG : th.hasGenesis g = true)
    (hFG : ∀ (N : node) (R : ℕ), th.fromGenesis g N R = false)
    (hGL : th.genesisLoop g = false)
    (hVR : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 1 ≤ R ∧ R ≤ th.maxR)
    (hGE : ∀ (N : node) (R : ℕ), th.hasGenesisEdge g N R = true → R = 1 ∧ th.hasVertex g N R = true)
    (hR1 : ∀ (N : node), th.hasVertex g N 1 = true → th.hasGenesisEdge g N 1 = true)
    (hE : ∀ (N : node) (R : ℕ) (M : node) (K : ℕ), th.hasEdge g N R M K = true →
      th.hasVertex g N R = true ∧ th.hasVertex g M K = true ∧ K + 1 = R)
    (hP : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 2 ≤ R → ∃ M, th.hasEdge g N R M (R - 1) = true)
    (h_AllNodesContainsEveryNode : ∀ (n : node), n ∈ th.allNodes)
    (h_vertex_set_ext : ∀ (s t : vertexSet), (∀ (x : Vertex node), th.vertexMem x s = th.vertexMem x t) → s = t)
    (h_vertex_empty : ∀ (x : Vertex node), th.vertexMem x th.emptyVertices = false)
    (h_vertex_insert : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.insertVertex s y) = true ↔ th.vertexMem x s = true ∨ x = y)
    (h_vertex_remove : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.removeVertex s y) = true ↔ th.vertexMem x s = true ∧ ¬x = y)
    (h_vertex_choice : ∀ (s : vertexSet) (x : Vertex node),
      th.vertexMem x s = true → th.vertexMem (th.chooseVertex s) s = true)
    (h_subdag_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = false →
        (th.vertexMem x (th.subdagVertices g v) = true ↔
          ∀ (s : vertexSet),
            th.vertexMem v s = true →
              (∀ (p q : Vertex node),
                  th.vertexMem p s = true →
                    (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) →
                      (p = Vertex.genesis ∧
                            (q = Vertex.genesis ∧ th.genesisLoop g = true ∨
                              ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
                          ∃ n r,
                            p = Vertex.mk n r ∧
                              (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                                ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)) →
                        th.vertexMem q s = true) →
                th.vertexMem x s = true))
    (h_previous_round : ∀ (g : dagStore) (v : Vertex node),
      (∀ (x x_1 : ℕ),
          (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) →
            x < x_1 →
              ∀ (x_2 : Vertex node),
                th.vertexMem x_2 (th.subdagVertices g v) = true →
                  (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
                    (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
                      (∀ (k x_3 : ℕ),
                          (v = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, v = Vertex.mk n x_3) →
                            k < x_3 →
                              ∀ (x_4 : Vertex node),
                                th.vertexMem x_4 (th.subdagVertices g v) = true →
                                  (x_4 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_4 = Vertex.mk (th.leader r) r) →
                                    (x_4 = Vertex.genesis ∧ k = 0 ∨ ∃ n, x_4 = Vertex.mk n k) → k ≤ x) →
                        (∃ bound,
                            (v = Vertex.genesis ∧ bound = 0 ∨ ∃ n, v = Vertex.mk n bound) ∧
                              th.previousRound g v < bound ∧
                                ∃ x,
                                  th.vertexMem x (th.subdagVertices g v) = true ∧
                                    (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
                                      (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨
                                        ∃ n, x = Vertex.mk n (th.previousRound g v))) ∧
                          ∀ (k x : ℕ),
                            (v = Vertex.genesis ∧ x = 0 ∨ ∃ n, v = Vertex.mk n x) →
                              k < x →
                                ∀ (x : Vertex node),
                                  th.vertexMem x (th.subdagVertices g v) = true →
                                    (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) →
                                      (x = Vertex.genesis ∧ k = 0 ∨ ∃ n, x = Vertex.mk n k) → k ≤ th.previousRound g v) ∧
        ((∀ (x x_1 : ℕ),
            (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) →
              x < x_1 →
                ∀ (x_2 : Vertex node),
                  th.vertexMem x_2 (th.subdagVertices g v) = true →
                    (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
                      (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
                        ∃ x_3 x_4,
                          (v = Vertex.genesis ∧ x_4 = 0 ∨ ∃ n, v = Vertex.mk n x_4) ∧
                            x_3 < x_4 ∧
                              ∃ x_5,
                                th.vertexMem x_5 (th.subdagVertices g v) = true ∧
                                  (x_5 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_5 = Vertex.mk (th.leader r) r) ∧
                                    (x_5 = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, x_5 = Vertex.mk n x_3) ∧ x < x_3) →
          th.previousRound g v = th.emptyMaximum))
    (h_previous_candidates : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.previousCandidates g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
            (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨ ∃ n, x = Vertex.mk n (th.previousRound g v)))
    (h_remaining_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.remainingVertices g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          th.vertexMem x (th.subdagVertices g (th.chooseVertex (th.previousCandidates g v))) = false ∧ ¬x = v)
    (h_order_graph : ∀ (s : vertexSet) (q : List (Vertex node)),
      th.orderGraph s q = true ↔
        (∀ (x : Vertex node), th.vertexMem x s = false) ∧ q = [] ∨
          (∃ x, th.vertexMem x s = true) ∧
            ∃ earlierLog,
              th.orderGraph (th.removeVertex s (th.chooseVertex s)) earlierLog = true ∧
                q = earlierLog ++ [th.chooseVertex s])
    (h_order_value : ∀ (s : vertexSet) (x : List (Vertex node)), th.orderGraph s x = true → th.orderGraph s (th.orderValue s) = true)
    (h_linear_graph : ∀ (g : dagStore) (v : Vertex node) (q : List (Vertex node)),
      th.linearGraph g v q = true ↔
        (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
          (v = Vertex.genesis ∧ q = [] ∨
            ¬v = Vertex.genesis ∧
              ∃ earlierLog,
                th.linearGraph g (th.chooseVertex (th.previousCandidates g v)) earlierLog = true ∧
                  ∃ x, th.orderGraph (th.remainingVertices g v) x = true ∧ q = earlierLog ++ (x ++ [v])))
    (h_linear_total : ∀ (g : dagStore),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            ∃ q, th.linearGraph g v q = true) →
        ∃ f,
          ∀ (v : Vertex node),
            (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
              th.linearAt g f v =
                if v = Vertex.genesis then []
                else
                  th.linearAt g f (th.chooseVertex (th.previousCandidates g v)) ++
                    (th.orderValue (th.remainingVertices g v) ++ [v]))
    (h_linear_select : ∀ (g : dagStore) (x : linearTable),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g x v =
              if v = Vertex.genesis then []
              else
                th.linearAt g x (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v])) →
        ∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g (th.chosenLinear g) v =
              if v = Vertex.genesis then []
              else
                th.linearAt g (th.chosenLinear g) (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v]))
    (h_linear_read : ∀ (g : dagStore) (v : Vertex node) (x : linearTable),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g x v =
              if v = Vertex.genesis then []
              else
                th.linearAt g x (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v])) →
        th.linearValue g v = th.linearAt g (th.chosenLinear g) v)
    (h_descendant_domain : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.descendantDomain g v) = true ↔
          (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∨ x = v))
    (h_descendant_children : ∀ (g : dagStore) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.childrenOfSet g s) = true ↔
          ∃ p,
            th.vertexMem p s = true ∧
              (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
                (p = Vertex.genesis ∧
                    (x = Vertex.genesis ∧ th.genesisLoop g = true ∨
                      ∃ m k, x = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
                  ∃ n r,
                    p = Vertex.mk n r ∧
                      (x = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                        ∃ m k, x = Vertex.mk m k ∧ th.hasEdge g n r m k = true))))
    (h_descendant_equation : ∀ (g : dagStore) (v : Vertex node) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
        (∀ (p : Vertex node), th.vertexMem p s = true → th.vertexMem p (th.descendantDomain g v) = true) →
          (th.vertexMem x (th.descendants g (th.descendantDomain g v) s) = true ↔
            (∃ p, th.vertexMem p s = true) ∧
              (th.vertexMem x (th.childrenOfSet g s) = true ∨
                th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.childrenOfSet g s)) = true)))
    (h_descendant_read : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.subdagVertices g v) = true ↔
          x = v ∨ th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.insertVertex th.emptyVertices v)) = true))
    (n0 : node) (r0 : ℕ)
    (hv : th.hasVertex g n0 r0 = true) (n : node) (r : ℕ) (m : node) (k : ℕ)
    (hx : th.vertexMem (Vertex.mk n r) (th.subdagVertices g (Vertex.mk n0 r0)) = true)
    (he : th.hasEdge g n r m k = true) :
    th.vertexMem (Vertex.mk m k) (th.subdagVertices g (Vertex.mk n0 r0)) = true := by
  have SC := subdag_char th g hG hFG hGL hVR hGE hR1 hE hP h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty
    h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates
    h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read
    h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read
    (Vertex.mk n0 r0) (Or.inr ⟨n0, r0, rfl, hv⟩)
  exact (SC (Vertex.mk m k)).2 (((SC (Vertex.mk n r)).1 hx).tail
    ⟨Or.inr ⟨m, k, rfl, (hE n r m k he).2.1⟩, Or.inr ⟨n, r, rfl, Or.inr ⟨m, k, rfl, he⟩⟩⟩)
end

-- lemma module LinStableAdv
section
theorem linstable_wf_advance {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (g : dagStore)
    (hG : th.hasGenesis g = true)
    (hFG : ∀ (N : node) (R : ℕ), th.fromGenesis g N R = false)
    (hGL : th.genesisLoop g = false)
    (hVR : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 1 ≤ R ∧ R ≤ th.maxR)
    (hGE : ∀ (N : node) (R : ℕ), th.hasGenesisEdge g N R = true → R = 1 ∧ th.hasVertex g N R = true)
    (hR1 : ∀ (N : node), th.hasVertex g N 1 = true → th.hasGenesisEdge g N 1 = true)
    (hE : ∀ (N : node) (R : ℕ) (M : node) (K : ℕ), th.hasEdge g N R M K = true →
      th.hasVertex g N R = true ∧ th.hasVertex g M K = true ∧ K + 1 = R)
    (hP : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 2 ≤ R → ∃ M, th.hasEdge g N R M (R - 1) = true)
    (h_dag_advance_genesis : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ),
      th.hasGenesis (th.advanceDag g self r d) = th.hasGenesis g)
    (h_dag_advance_vertex : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ) (n : node) (k : ℕ),
      th.hasVertex (th.advanceDag g self r d) n k = true ↔ th.hasVertex g n k = true ∨ n = self ∧ k = r)
    (h_dag_advance_genesis_edges : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ) (n : node) (k : ℕ),
      th.hasGenesisEdge (th.advanceDag g self r d) n k = th.hasGenesisEdge g n k)
    (h_dag_advance_edge : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ) (n : node) (i : ℕ) (m : node) (j : ℕ),
      th.hasEdge (th.advanceDag g self r d) n i m j = true ↔
        th.hasEdge g n i m j = true ∨ n = self ∧ i = r ∧ j = r - 1 ∧ m ∈ d)
    (h_dag_advance_from_genesis : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ),
      (∀ (n : node) (k : ℕ), th.fromGenesis (th.advanceDag g self r d) n k = th.fromGenesis g n k) ∧
        th.genesisLoop (th.advanceDag g self r d) = th.genesisLoop g)
    (self : node) (r : ℕ) (d : Finset node) (hr2 : 2 ≤ r) (hrmax : r ≤ th.maxR)
    (hd : ∀ m ∈ d, th.hasVertex g m (r - 1) = true) (hdne : ∃ m, m ∈ d) :
    th.hasGenesis (th.advanceDag g self r d) = true ∧
    (∀ (N : node) (R : ℕ), th.fromGenesis (th.advanceDag g self r d) N R = false) ∧
    th.genesisLoop (th.advanceDag g self r d) = false ∧
    (∀ (N : node) (R : ℕ), th.hasVertex (th.advanceDag g self r d) N R = true → 1 ≤ R ∧ R ≤ th.maxR) ∧
    (∀ (N : node) (R : ℕ), th.hasGenesisEdge (th.advanceDag g self r d) N R = true →
      R = 1 ∧ th.hasVertex (th.advanceDag g self r d) N R = true) ∧
    (∀ (N : node), th.hasVertex (th.advanceDag g self r d) N 1 = true →
      th.hasGenesisEdge (th.advanceDag g self r d) N 1 = true) ∧
    (∀ (N : node) (R : ℕ) (M : node) (K : ℕ), th.hasEdge (th.advanceDag g self r d) N R M K = true →
      th.hasVertex (th.advanceDag g self r d) N R = true ∧ th.hasVertex (th.advanceDag g self r d) M K = true ∧
        K + 1 = R) ∧
    (∀ (N : node) (R : ℕ), th.hasVertex (th.advanceDag g self r d) N R = true → 2 ≤ R →
      ∃ M, th.hasEdge (th.advanceDag g self r d) N R M (R - 1) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_dag_advance_genesis]; exact hG
  · intro N R; rw [(h_dag_advance_from_genesis d g self r).1]; exact hFG N R
  · rw [(h_dag_advance_from_genesis d g self r).2]; exact hGL
  · intro N R h
    rcases (h_dag_advance_vertex d g self r N R).1 h with h | ⟨_, h2⟩
    · exact hVR N R h
    · omega
  · intro N R h
    rw [h_dag_advance_genesis_edges] at h
    obtain ⟨h1, h2⟩ := hGE N R h
    exact ⟨h1, (h_dag_advance_vertex d g self r N R).2 (Or.inl h2)⟩
  · intro N h
    rcases (h_dag_advance_vertex d g self r N 1).1 h with h | ⟨_, h1⟩
    · rw [h_dag_advance_genesis_edges]; exact hR1 N h
    · omega
  · intro N R M K h
    rcases (h_dag_advance_edge d g self r N R M K).1 h with h | ⟨h1, h2, h3, hm⟩
    · obtain ⟨h1, h2, h3⟩ := hE N R M K h
      exact ⟨(h_dag_advance_vertex d g self r N R).2 (Or.inl h1),
        (h_dag_advance_vertex d g self r M K).2 (Or.inl h2), h3⟩
    · subst h1 h2 h3
      exact ⟨(h_dag_advance_vertex d g N R N R).2 (Or.inr ⟨rfl, rfl⟩),
        (h_dag_advance_vertex d g N R M (R - 1)).2 (Or.inl (hd M hm)), by omega⟩
  · intro N R h hR
    rcases (h_dag_advance_vertex d g self r N R).1 h with h | ⟨h1, h2⟩
    · obtain ⟨M, hM⟩ := hP N R h hR
      exact ⟨M, (h_dag_advance_edge d g self r N R M (R - 1)).2 (Or.inl hM)⟩
    · obtain ⟨M, hM⟩ := hdne
      exact ⟨M, (h_dag_advance_edge d g self r N R M (R - 1)).2 (Or.inr ⟨h1, h2, by rw [h2], hM⟩)⟩

theorem linstable_step_advance {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (g : dagStore)
    (hG : th.hasGenesis g = true)
    (hFG : ∀ (N : node) (R : ℕ), th.fromGenesis g N R = false)
    (hE : ∀ (N : node) (R : ℕ) (M : node) (K : ℕ), th.hasEdge g N R M K = true →
      th.hasVertex g N R = true ∧ th.hasVertex g M K = true ∧ K + 1 = R)
    (h_dag_advance_genesis_edges : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ) (n : node) (k : ℕ),
      th.hasGenesisEdge (th.advanceDag g self r d) n k = th.hasGenesisEdge g n k)
    (h_dag_advance_edge : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ) (n : node) (i : ℕ) (m : node) (j : ℕ),
      th.hasEdge (th.advanceDag g self r d) n i m j = true ↔
        th.hasEdge g n i m j = true ∨ n = self ∧ i = r ∧ j = r - 1 ∧ m ∈ d)
    (h_dag_advance_from_genesis : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ),
      (∀ (n : node) (k : ℕ), th.fromGenesis (th.advanceDag g self r d) n k = th.fromGenesis g n k) ∧
        th.genesisLoop (th.advanceDag g self r d) = th.genesisLoop g)
    (self : node) (r : ℕ) (d : Finset node) (hfresh : th.hasVertex g self r = false)
    (p q : Vertex node)
    (hp : p = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, p = Vertex.mk n r ∧ th.hasVertex g n r = true)
    (h : (q = Vertex.genesis ∧ th.hasGenesis (th.advanceDag g self r d) = true ∨
          ∃ n r0, q = Vertex.mk n r0 ∧ th.hasVertex (th.advanceDag g self r d) n r0 = true) ∧
        (p = Vertex.genesis ∧
            (q = Vertex.genesis ∧ th.genesisLoop (th.advanceDag g self r d) = true ∨
              ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis (th.advanceDag g self r d) m k = true) ∨
          ∃ n r0, p = Vertex.mk n r0 ∧
            (q = Vertex.genesis ∧ th.hasGenesisEdge (th.advanceDag g self r d) n r0 = true ∨
              ∃ m k, q = Vertex.mk m k ∧ th.hasEdge (th.advanceDag g self r d) n r0 m k = true))) :
    (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
        (p = Vertex.genesis ∧
            (q = Vertex.genesis ∧ th.genesisLoop g = true ∨ ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
          ∃ n r, p = Vertex.mk n r ∧
            (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
              ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)) := by
  obtain ⟨_, harc⟩ := h
  rcases harc with ⟨rfl, hq2⟩ | ⟨n, r0, rfl, hq2⟩
  · rw [(h_dag_advance_from_genesis d g self r).2] at hq2
    rcases hq2 with ⟨rfl, hl⟩ | ⟨m, k, rfl, hf⟩
    · exact ⟨Or.inl ⟨rfl, hG⟩, Or.inl ⟨rfl, Or.inl ⟨rfl, hl⟩⟩⟩
    · rw [(h_dag_advance_from_genesis d g self r).1, hFG] at hf
      cases hf
  · rcases hp with ⟨hp, _⟩ | ⟨n', r', hp, hvp⟩
    · cases hp
    · cases hp
      rcases hq2 with ⟨rfl, he⟩ | ⟨m, k, rfl, he⟩
      · rw [h_dag_advance_genesis_edges] at he
        exact ⟨Or.inl ⟨rfl, hG⟩, Or.inr ⟨_, _, rfl, Or.inl ⟨rfl, he⟩⟩⟩
      · rcases (h_dag_advance_edge d g self r _ _ m k).1 he with he | ⟨h1, h2, _, _⟩
        · exact ⟨Or.inr ⟨m, k, rfl, (hE _ _ _ _ he).2.1⟩, Or.inr ⟨_, _, rfl, Or.inr ⟨m, k, rfl, he⟩⟩⟩
        · subst h1 h2
          rw [hfresh] at hvp; cases hvp

theorem linstable_mono_advance {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_dag_advance_genesis : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ),
      th.hasGenesis (th.advanceDag g self r d) = th.hasGenesis g)
    (h_dag_advance_vertex : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ) (n : node) (k : ℕ),
      th.hasVertex (th.advanceDag g self r d) n k = true ↔ th.hasVertex g n k = true ∨ n = self ∧ k = r)
    (h_dag_advance_genesis_edges : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ) (n : node) (k : ℕ),
      th.hasGenesisEdge (th.advanceDag g self r d) n k = th.hasGenesisEdge g n k)
    (h_dag_advance_edge : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ) (n : node) (i : ℕ) (m : node) (j : ℕ),
      th.hasEdge (th.advanceDag g self r d) n i m j = true ↔
        th.hasEdge g n i m j = true ∨ n = self ∧ i = r ∧ j = r - 1 ∧ m ∈ d)
    (h_dag_advance_from_genesis : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ),
      (∀ (n : node) (k : ℕ), th.fromGenesis (th.advanceDag g self r d) n k = th.fromGenesis g n k) ∧
        th.genesisLoop (th.advanceDag g self r d) = th.genesisLoop g)
    (g : dagStore) (self : node) (r : ℕ) (d : Finset node)
    (p q : Vertex node)
    (h : (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
        (p = Vertex.genesis ∧
            (q = Vertex.genesis ∧ th.genesisLoop g = true ∨ ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
          ∃ n r, p = Vertex.mk n r ∧
            (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
              ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true))) :
    (q = Vertex.genesis ∧ th.hasGenesis (th.advanceDag g self r d) = true ∨
          ∃ n r0, q = Vertex.mk n r0 ∧ th.hasVertex (th.advanceDag g self r d) n r0 = true) ∧
        (p = Vertex.genesis ∧
            (q = Vertex.genesis ∧ th.genesisLoop (th.advanceDag g self r d) = true ∨
              ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis (th.advanceDag g self r d) m k = true) ∨
          ∃ n r0, p = Vertex.mk n r0 ∧
            (q = Vertex.genesis ∧ th.hasGenesisEdge (th.advanceDag g self r d) n r0 = true ∨
              ∃ m k, q = Vertex.mk m k ∧ th.hasEdge (th.advanceDag g self r d) n r0 m k = true)) := by
  obtain ⟨hq, harc⟩ := h
  refine ⟨?_, ?_⟩
  · rcases hq with ⟨h1, h⟩ | ⟨n, k, h1, h⟩
    · exact Or.inl ⟨h1, by rw [h_dag_advance_genesis]; exact h⟩
    · exact Or.inr ⟨n, k, h1, (h_dag_advance_vertex _ _ _ _ _ _).2 (Or.inl h)⟩
  · rcases harc with ⟨h0, ⟨h1, h⟩ | ⟨m, k, h1, h⟩⟩ | ⟨n, r0, h0, ⟨h1, h⟩ | ⟨m, k, h1, h⟩⟩
    · exact Or.inl ⟨h0, Or.inl ⟨h1, by rw [(h_dag_advance_from_genesis d g self r).2]; exact h⟩⟩
    · exact Or.inl ⟨h0, Or.inr ⟨m, k, h1, by rw [(h_dag_advance_from_genesis d g self r).1]; exact h⟩⟩
    · exact Or.inr ⟨n, r0, h0, Or.inl ⟨h1, by rw [h_dag_advance_genesis_edges]; exact h⟩⟩
    · exact Or.inr ⟨n, r0, h0, Or.inr ⟨m, k, h1, (h_dag_advance_edge _ _ _ _ _ _ _ _).2 (Or.inl h)⟩⟩
end

-- lemma module LinStableStart
section
theorem linstable_wf_start {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (g : dagStore)
    (hG : th.hasGenesis g = true)
    (hFG : ∀ (N : node) (R : ℕ), th.fromGenesis g N R = false)
    (hGL : th.genesisLoop g = false)
    (hVR : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 1 ≤ R ∧ R ≤ th.maxR)
    (hGE : ∀ (N : node) (R : ℕ), th.hasGenesisEdge g N R = true → R = 1 ∧ th.hasVertex g N R = true)
    (hR1 : ∀ (N : node), th.hasVertex g N 1 = true → th.hasGenesisEdge g N 1 = true)
    (hE : ∀ (N : node) (R : ℕ) (M : node) (K : ℕ), th.hasEdge g N R M K = true →
      th.hasVertex g N R = true ∧ th.hasVertex g M K = true ∧ K + 1 = R)
    (hP : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 2 ≤ R → ∃ M, th.hasEdge g N R M (R - 1) = true)
    (h_dag_start_genesis : ∀ (g : dagStore) (self : node), th.hasGenesis (th.startDag g self) = th.hasGenesis g)
    (h_dag_start_vertex : ∀ (g : dagStore) (self n : node) (r : ℕ),
      th.hasVertex (th.startDag g self) n r = true ↔ th.hasVertex g n r = true ∨ n = self ∧ r = 1)
    (h_dag_start_edge : ∀ (g : dagStore) (self n : node) (r : ℕ),
      th.hasGenesisEdge (th.startDag g self) n r = true ↔ th.hasGenesisEdge g n r = true ∨ n = self ∧ r = 1)
    (h_dag_start_other_edges : ∀ (g : dagStore) (self n : node) (r : ℕ) (m : node) (k : ℕ),
      th.hasEdge (th.startDag g self) n r m k = th.hasEdge g n r m k)
    (h_dag_start_from_genesis : ∀ (g : dagStore) (self : node),
      (∀ (n : node) (r : ℕ), th.fromGenesis (th.startDag g self) n r = th.fromGenesis g n r) ∧
        th.genesisLoop (th.startDag g self) = th.genesisLoop g)
    (self : node) (hmax : 1 ≤ th.maxR) :
    th.hasGenesis (th.startDag g self) = true ∧
    (∀ (N : node) (R : ℕ), th.fromGenesis (th.startDag g self) N R = false) ∧
    th.genesisLoop (th.startDag g self) = false ∧
    (∀ (N : node) (R : ℕ), th.hasVertex (th.startDag g self) N R = true → 1 ≤ R ∧ R ≤ th.maxR) ∧
    (∀ (N : node) (R : ℕ), th.hasGenesisEdge (th.startDag g self) N R = true →
      R = 1 ∧ th.hasVertex (th.startDag g self) N R = true) ∧
    (∀ (N : node), th.hasVertex (th.startDag g self) N 1 = true →
      th.hasGenesisEdge (th.startDag g self) N 1 = true) ∧
    (∀ (N : node) (R : ℕ) (M : node) (K : ℕ), th.hasEdge (th.startDag g self) N R M K = true →
      th.hasVertex (th.startDag g self) N R = true ∧ th.hasVertex (th.startDag g self) M K = true ∧
        K + 1 = R) ∧
    (∀ (N : node) (R : ℕ), th.hasVertex (th.startDag g self) N R = true → 2 ≤ R →
      ∃ M, th.hasEdge (th.startDag g self) N R M (R - 1) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_dag_start_genesis]; exact hG
  · intro N R; rw [(h_dag_start_from_genesis g self).1]; exact hFG N R
  · rw [(h_dag_start_from_genesis g self).2]; exact hGL
  · intro N R h
    rcases (h_dag_start_vertex g self N R).1 h with h | ⟨_, h2⟩
    · exact hVR N R h
    · omega
  · intro N R h
    rcases (h_dag_start_edge g self N R).1 h with h | ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := hGE N R h
      exact ⟨h1, (h_dag_start_vertex g self N R).2 (Or.inl h2)⟩
    · exact ⟨h2, (h_dag_start_vertex g self N R).2 (Or.inr ⟨h1, h2⟩)⟩
  · intro N h
    rcases (h_dag_start_vertex g self N 1).1 h with h | ⟨h1, _⟩
    · exact (h_dag_start_edge g self N 1).2 (Or.inl (hR1 N h))
    · exact (h_dag_start_edge g self N 1).2 (Or.inr ⟨h1, rfl⟩)
  · intro N R M K h
    rw [h_dag_start_other_edges] at h
    obtain ⟨h1, h2, h3⟩ := hE N R M K h
    exact ⟨(h_dag_start_vertex g self N R).2 (Or.inl h1),
      (h_dag_start_vertex g self M K).2 (Or.inl h2), h3⟩
  · intro N R h hR
    rcases (h_dag_start_vertex g self N R).1 h with h | ⟨_, h2⟩
    · obtain ⟨M, hM⟩ := hP N R h hR
      exact ⟨M, by rw [h_dag_start_other_edges]; exact hM⟩
    · omega

theorem linstable_step_start {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (g : dagStore)
    (hG : th.hasGenesis g = true)
    (hFG : ∀ (N : node) (R : ℕ), th.fromGenesis g N R = false)
    (hE : ∀ (N : node) (R : ℕ) (M : node) (K : ℕ), th.hasEdge g N R M K = true →
      th.hasVertex g N R = true ∧ th.hasVertex g M K = true ∧ K + 1 = R)
    (h_dag_start_edge : ∀ (g : dagStore) (self n : node) (r : ℕ),
      th.hasGenesisEdge (th.startDag g self) n r = true ↔ th.hasGenesisEdge g n r = true ∨ n = self ∧ r = 1)
    (h_dag_start_other_edges : ∀ (g : dagStore) (self n : node) (r : ℕ) (m : node) (k : ℕ),
      th.hasEdge (th.startDag g self) n r m k = th.hasEdge g n r m k)
    (h_dag_start_from_genesis : ∀ (g : dagStore) (self : node),
      (∀ (n : node) (r : ℕ), th.fromGenesis (th.startDag g self) n r = th.fromGenesis g n r) ∧
        th.genesisLoop (th.startDag g self) = th.genesisLoop g)
    (self : node) (hfresh : th.hasVertex g self 1 = false)
    (p q : Vertex node)
    (hp : p = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, p = Vertex.mk n r ∧ th.hasVertex g n r = true)
    (h : (q = Vertex.genesis ∧ th.hasGenesis (th.startDag g self) = true ∨
          ∃ n r0, q = Vertex.mk n r0 ∧ th.hasVertex (th.startDag g self) n r0 = true) ∧
        (p = Vertex.genesis ∧
            (q = Vertex.genesis ∧ th.genesisLoop (th.startDag g self) = true ∨
              ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis (th.startDag g self) m k = true) ∨
          ∃ n r0, p = Vertex.mk n r0 ∧
            (q = Vertex.genesis ∧ th.hasGenesisEdge (th.startDag g self) n r0 = true ∨
              ∃ m k, q = Vertex.mk m k ∧ th.hasEdge (th.startDag g self) n r0 m k = true))) :
    (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
        (p = Vertex.genesis ∧
            (q = Vertex.genesis ∧ th.genesisLoop g = true ∨ ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
          ∃ n r, p = Vertex.mk n r ∧
            (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
              ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)) := by
  obtain ⟨_, harc⟩ := h
  rcases harc with ⟨rfl, hq2⟩ | ⟨n, r0, rfl, hq2⟩
  · rw [(h_dag_start_from_genesis g self).2] at hq2
    rcases hq2 with ⟨rfl, hl⟩ | ⟨m, k, rfl, hf⟩
    · exact ⟨Or.inl ⟨rfl, hG⟩, Or.inl ⟨rfl, Or.inl ⟨rfl, hl⟩⟩⟩
    · rw [(h_dag_start_from_genesis g self).1, hFG] at hf
      cases hf
  · rcases hp with ⟨hp, _⟩ | ⟨n', r', hp, hvp⟩
    · cases hp
    · cases hp
      rcases hq2 with ⟨rfl, he⟩ | ⟨m, k, rfl, he⟩
      · rcases (h_dag_start_edge g self _ _).1 he with he | ⟨h1, h2⟩
        · exact ⟨Or.inl ⟨rfl, hG⟩, Or.inr ⟨_, _, rfl, Or.inl ⟨rfl, he⟩⟩⟩
        · subst h1 h2
          rw [hfresh] at hvp; cases hvp
      · rw [h_dag_start_other_edges] at he
        exact ⟨Or.inr ⟨m, k, rfl, (hE _ _ _ _ he).2.1⟩, Or.inr ⟨_, _, rfl, Or.inr ⟨m, k, rfl, he⟩⟩⟩

theorem linstable_mono_start {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_dag_start_genesis : ∀ (g : dagStore) (self : node), th.hasGenesis (th.startDag g self) = th.hasGenesis g)
    (h_dag_start_vertex : ∀ (g : dagStore) (self n : node) (r : ℕ),
      th.hasVertex (th.startDag g self) n r = true ↔ th.hasVertex g n r = true ∨ n = self ∧ r = 1)
    (h_dag_start_edge : ∀ (g : dagStore) (self n : node) (r : ℕ),
      th.hasGenesisEdge (th.startDag g self) n r = true ↔ th.hasGenesisEdge g n r = true ∨ n = self ∧ r = 1)
    (h_dag_start_other_edges : ∀ (g : dagStore) (self n : node) (r : ℕ) (m : node) (k : ℕ),
      th.hasEdge (th.startDag g self) n r m k = th.hasEdge g n r m k)
    (h_dag_start_from_genesis : ∀ (g : dagStore) (self : node),
      (∀ (n : node) (r : ℕ), th.fromGenesis (th.startDag g self) n r = th.fromGenesis g n r) ∧
        th.genesisLoop (th.startDag g self) = th.genesisLoop g)
    (g : dagStore) (self : node)
    (p q : Vertex node)
    (h : (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
        (p = Vertex.genesis ∧
            (q = Vertex.genesis ∧ th.genesisLoop g = true ∨ ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
          ∃ n r, p = Vertex.mk n r ∧
            (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
              ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true))) :
    (q = Vertex.genesis ∧ th.hasGenesis (th.startDag g self) = true ∨
          ∃ n r0, q = Vertex.mk n r0 ∧ th.hasVertex (th.startDag g self) n r0 = true) ∧
        (p = Vertex.genesis ∧
            (q = Vertex.genesis ∧ th.genesisLoop (th.startDag g self) = true ∨
              ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis (th.startDag g self) m k = true) ∨
          ∃ n r0, p = Vertex.mk n r0 ∧
            (q = Vertex.genesis ∧ th.hasGenesisEdge (th.startDag g self) n r0 = true ∨
              ∃ m k, q = Vertex.mk m k ∧ th.hasEdge (th.startDag g self) n r0 m k = true)) := by
  obtain ⟨hq, harc⟩ := h
  refine ⟨?_, ?_⟩
  · rcases hq with ⟨h1, h⟩ | ⟨n, k, h1, h⟩
    · exact Or.inl ⟨h1, by rw [h_dag_start_genesis]; exact h⟩
    · exact Or.inr ⟨n, k, h1, (h_dag_start_vertex _ _ _ _).2 (Or.inl h)⟩
  · rcases harc with ⟨h0, ⟨h1, h⟩ | ⟨m, k, h1, h⟩⟩ | ⟨n, r0, h0, ⟨h1, h⟩ | ⟨m, k, h1, h⟩⟩
    · exact Or.inl ⟨h0, Or.inl ⟨h1, by rw [(h_dag_start_from_genesis g self).2]; exact h⟩⟩
    · exact Or.inl ⟨h0, Or.inr ⟨m, k, h1, by rw [(h_dag_start_from_genesis g self).1]; exact h⟩⟩
    · exact Or.inr ⟨n, r0, h0, Or.inl ⟨h1, (h_dag_start_edge _ _ _ _).2 (Or.inl h)⟩⟩
    · exact Or.inr ⟨n, r0, h0, Or.inr ⟨m, k, h1, by rw [h_dag_start_other_edges]; exact h⟩⟩
end

-- lemma module LinCorePrev
section
theorem linCore_greatest (Q : ℕ → Prop) :
    ∀ r, Q 0 → (∀ k, Q k → k ≤ r) → ∃ p, Q p ∧ ∀ k, Q k → k ≤ p := by
  intro r
  induction r with
  | zero => intro h0 hb; exact ⟨0, h0, hb⟩
  | succ r ih =>
    intro h0 hb
    by_cases hq : Q (r + 1)
    · exact ⟨r + 1, hq, hb⟩
    · apply ih h0
      intro k hk
      have h1 := hb k hk
      rcases Nat.lt_or_ge k (r + 1) with h | h
      · omega
      · have h2 : k = r + 1 := by omega
        subst h2
        exact absurd hk hq

theorem prev_leader_char {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (g : dagStore)
    (hG : th.hasGenesis g = true)
    (hFG : ∀ (N : node) (R : ℕ), th.fromGenesis g N R = false)
    (hGL : th.genesisLoop g = false)
    (hVR : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 1 ≤ R ∧ R ≤ th.maxR)
    (hGE : ∀ (N : node) (R : ℕ), th.hasGenesisEdge g N R = true → R = 1 ∧ th.hasVertex g N R = true)
    (hR1 : ∀ (N : node), th.hasVertex g N 1 = true → th.hasGenesisEdge g N 1 = true)
    (hE : ∀ (N : node) (R : ℕ) (M : node) (K : ℕ), th.hasEdge g N R M K = true →
      th.hasVertex g N R = true ∧ th.hasVertex g M K = true ∧ K + 1 = R)
    (hP : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 2 ≤ R → ∃ M, th.hasEdge g N R M (R - 1) = true)
    (h_AllNodesContainsEveryNode : ∀ (n : node), n ∈ th.allNodes)
    (h_vertex_set_ext : ∀ (s t : vertexSet), (∀ (x : Vertex node), th.vertexMem x s = th.vertexMem x t) → s = t)
    (h_vertex_empty : ∀ (x : Vertex node), th.vertexMem x th.emptyVertices = false)
    (h_vertex_insert : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.insertVertex s y) = true ↔ th.vertexMem x s = true ∨ x = y)
    (h_vertex_remove : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.removeVertex s y) = true ↔ th.vertexMem x s = true ∧ ¬x = y)
    (h_vertex_choice : ∀ (s : vertexSet) (x : Vertex node),
      th.vertexMem x s = true → th.vertexMem (th.chooseVertex s) s = true)
    (h_subdag_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = false →
        (th.vertexMem x (th.subdagVertices g v) = true ↔
          ∀ (s : vertexSet),
            th.vertexMem v s = true →
              (∀ (p q : Vertex node),
                  th.vertexMem p s = true →
                    (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) →
                      (p = Vertex.genesis ∧
                            (q = Vertex.genesis ∧ th.genesisLoop g = true ∨
                              ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
                          ∃ n r,
                            p = Vertex.mk n r ∧
                              (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                                ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)) →
                        th.vertexMem q s = true) →
                th.vertexMem x s = true))
    (h_previous_round : ∀ (g : dagStore) (v : Vertex node),
      (∀ (x x_1 : ℕ),
          (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) →
            x < x_1 →
              ∀ (x_2 : Vertex node),
                th.vertexMem x_2 (th.subdagVertices g v) = true →
                  (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
                    (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
                      (∀ (k x_3 : ℕ),
                          (v = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, v = Vertex.mk n x_3) →
                            k < x_3 →
                              ∀ (x_4 : Vertex node),
                                th.vertexMem x_4 (th.subdagVertices g v) = true →
                                  (x_4 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_4 = Vertex.mk (th.leader r) r) →
                                    (x_4 = Vertex.genesis ∧ k = 0 ∨ ∃ n, x_4 = Vertex.mk n k) → k ≤ x) →
                        (∃ bound,
                            (v = Vertex.genesis ∧ bound = 0 ∨ ∃ n, v = Vertex.mk n bound) ∧
                              th.previousRound g v < bound ∧
                                ∃ x,
                                  th.vertexMem x (th.subdagVertices g v) = true ∧
                                    (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
                                      (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨
                                        ∃ n, x = Vertex.mk n (th.previousRound g v))) ∧
                          ∀ (k x : ℕ),
                            (v = Vertex.genesis ∧ x = 0 ∨ ∃ n, v = Vertex.mk n x) →
                              k < x →
                                ∀ (x : Vertex node),
                                  th.vertexMem x (th.subdagVertices g v) = true →
                                    (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) →
                                      (x = Vertex.genesis ∧ k = 0 ∨ ∃ n, x = Vertex.mk n k) → k ≤ th.previousRound g v) ∧
        ((∀ (x x_1 : ℕ),
            (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) →
              x < x_1 →
                ∀ (x_2 : Vertex node),
                  th.vertexMem x_2 (th.subdagVertices g v) = true →
                    (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
                      (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
                        ∃ x_3 x_4,
                          (v = Vertex.genesis ∧ x_4 = 0 ∨ ∃ n, v = Vertex.mk n x_4) ∧
                            x_3 < x_4 ∧
                              ∃ x_5,
                                th.vertexMem x_5 (th.subdagVertices g v) = true ∧
                                  (x_5 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_5 = Vertex.mk (th.leader r) r) ∧
                                    (x_5 = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, x_5 = Vertex.mk n x_3) ∧ x < x_3) →
          th.previousRound g v = th.emptyMaximum))
    (h_previous_candidates : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.previousCandidates g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
            (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨ ∃ n, x = Vertex.mk n (th.previousRound g v)))
    (h_remaining_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.remainingVertices g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          th.vertexMem x (th.subdagVertices g (th.chooseVertex (th.previousCandidates g v))) = false ∧ ¬x = v)
    (h_order_graph : ∀ (s : vertexSet) (q : List (Vertex node)),
      th.orderGraph s q = true ↔
        (∀ (x : Vertex node), th.vertexMem x s = false) ∧ q = [] ∨
          (∃ x, th.vertexMem x s = true) ∧
            ∃ earlierLog,
              th.orderGraph (th.removeVertex s (th.chooseVertex s)) earlierLog = true ∧
                q = earlierLog ++ [th.chooseVertex s])
    (h_order_value : ∀ (s : vertexSet) (x : List (Vertex node)), th.orderGraph s x = true → th.orderGraph s (th.orderValue s) = true)
    (h_linear_graph : ∀ (g : dagStore) (v : Vertex node) (q : List (Vertex node)),
      th.linearGraph g v q = true ↔
        (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
          (v = Vertex.genesis ∧ q = [] ∨
            ¬v = Vertex.genesis ∧
              ∃ earlierLog,
                th.linearGraph g (th.chooseVertex (th.previousCandidates g v)) earlierLog = true ∧
                  ∃ x, th.orderGraph (th.remainingVertices g v) x = true ∧ q = earlierLog ++ (x ++ [v])))
    (h_linear_total : ∀ (g : dagStore),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            ∃ q, th.linearGraph g v q = true) →
        ∃ f,
          ∀ (v : Vertex node),
            (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
              th.linearAt g f v =
                if v = Vertex.genesis then []
                else
                  th.linearAt g f (th.chooseVertex (th.previousCandidates g v)) ++
                    (th.orderValue (th.remainingVertices g v) ++ [v]))
    (h_linear_select : ∀ (g : dagStore) (x : linearTable),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g x v =
              if v = Vertex.genesis then []
              else
                th.linearAt g x (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v])) →
        ∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g (th.chosenLinear g) v =
              if v = Vertex.genesis then []
              else
                th.linearAt g (th.chosenLinear g) (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v]))
    (h_linear_read : ∀ (g : dagStore) (v : Vertex node) (x : linearTable),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g x v =
              if v = Vertex.genesis then []
              else
                th.linearAt g x (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v])) →
        th.linearValue g v = th.linearAt g (th.chosenLinear g) v)
    (h_descendant_domain : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.descendantDomain g v) = true ↔
          (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∨ x = v))
    (h_descendant_children : ∀ (g : dagStore) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.childrenOfSet g s) = true ↔
          ∃ p,
            th.vertexMem p s = true ∧
              (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
                (p = Vertex.genesis ∧
                    (x = Vertex.genesis ∧ th.genesisLoop g = true ∨
                      ∃ m k, x = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
                  ∃ n r,
                    p = Vertex.mk n r ∧
                      (x = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                        ∃ m k, x = Vertex.mk m k ∧ th.hasEdge g n r m k = true))))
    (h_descendant_equation : ∀ (g : dagStore) (v : Vertex node) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
        (∀ (p : Vertex node), th.vertexMem p s = true → th.vertexMem p (th.descendantDomain g v) = true) →
          (th.vertexMem x (th.descendants g (th.descendantDomain g v) s) = true ↔
            (∃ p, th.vertexMem p s = true) ∧
              (th.vertexMem x (th.childrenOfSet g s) = true ∨
                th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.childrenOfSet g s)) = true)))
    (h_descendant_read : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.subdagVertices g v) = true ↔
          x = v ∨ th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.insertVertex th.emptyVertices v)) = true))
    (n : node) (r : ℕ)
    (hv : th.hasVertex g n r = true) :
    (th.chooseVertex (th.previousCandidates g (Vertex.mk n r)) = Vertex.genesis ∨
      ∃ k, 0 < k ∧ k < r ∧
        th.chooseVertex (th.previousCandidates g (Vertex.mk n r)) = Vertex.mk (th.leader k) k ∧
        th.hasVertex g (th.leader k) k = true) ∧
    (∀ k, 0 < k → k < r →
      th.vertexMem (Vertex.mk (th.leader k) k) (th.subdagVertices g (Vertex.mk n r)) = true →
      ∃ k', k ≤ k' ∧ k' < r ∧
        th.chooseVertex (th.previousCandidates g (Vertex.mk n r)) = Vertex.mk (th.leader k') k') := by
  have SC := subdag_char th g hG hFG hGL hVR hGE hR1 hE hP h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty
    h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates
    h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read
    h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read
    (Vertex.mk n r) (Or.inr ⟨n, r, rfl, hv⟩)
  have hr1 := (hVR n r hv).1
  have hgen : th.vertexMem Vertex.genesis (th.subdagVertices g (Vertex.mk n r)) = true :=
    (SC Vertex.genesis).2 (linCore_genesis_reach th g hG hVR hR1 hE hP r n hv)
  have hmemdag : ∀ x, th.vertexMem x (th.subdagVertices g (Vertex.mk n r)) = true →
      x = Vertex.mk n r ∨
        (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) := by
    intro x hx
    have h := (SC x).1 hx
    cases h with
    | refl => exact Or.inl rfl
    | tail _ hbc => exact Or.inr hbc.1
  obtain ⟨p, ⟨hpr, x0, hx0, hx0L, hx0R⟩, hpmax⟩ := linCore_greatest
    (fun k => k < r ∧ ∃ x, th.vertexMem x (th.subdagVertices g (Vertex.mk n r)) = true ∧
      (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
      (x = Vertex.genesis ∧ k = 0 ∨ ∃ n, x = Vertex.mk n k)) r
    ⟨by omega, Vertex.genesis, hgen, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩ (fun k hk => le_of_lt hk.1)
  have hPR := (h_previous_round g (Vertex.mk n r)).1 p r (Or.inr ⟨n, rfl⟩) hpr x0 hx0 hx0L hx0R (by
    intro k x3 hx3 hk x4 hx4 hx4L hx4R
    obtain ⟨h, _⟩ | ⟨n', h⟩ := hx3
    · cases h
    · injection h with _ h2
      subst h2
      exact hpmax k ⟨hk, x4, hx4, hx4L, hx4R⟩)
  obtain ⟨⟨bound, hb, hprb, xw, hxw, hxwL, hxwR⟩, hprmax⟩ := hPR
  have hbr : bound = r := by
    obtain ⟨h, _⟩ | ⟨n', h⟩ := hb
    · cases h
    · injection h with _ h2
      exact h2.symm
  have hc := h_vertex_choice _ xw ((h_previous_candidates g (Vertex.mk n r) xw).2 ⟨hxw, hxwL, hxwR⟩)
  obtain ⟨hcS, hcL, hcR⟩ := (h_previous_candidates g (Vertex.mk n r) _).1 hc
  constructor
  · rcases hcL with hcg | ⟨k, hk0, hck⟩
    · exact Or.inl hcg
    · right
      have hkpr : k = th.previousRound g (Vertex.mk n r) := by
        rcases hcR with ⟨h, _⟩ | ⟨n', h⟩
        · rw [hck] at h; cases h
        · rw [hck] at h
          injection h with _ h2
      refine ⟨k, hk0, by omega, hck, ?_⟩
      rcases hmemdag _ hcS with h | ⟨h, _⟩ | ⟨n', r', h, hnr⟩
      · rw [hck] at h
        injection h with _ h2
        omega
      · rw [hck] at h; cases h
      · rw [hck] at h
        injection h with h1 h2
        subst h1
        subst h2
        exact hnr
  · intro k hk0 hkr hmem
    have hkle := hprmax k r (Or.inr ⟨n, rfl⟩) hkr _ hmem (Or.inr ⟨k, hk0, rfl⟩) (Or.inr ⟨th.leader k, rfl⟩)
    refine ⟨th.previousRound g (Vertex.mk n r), hkle, by omega, ?_⟩
    rcases hcL with hcg | ⟨j, hj0, hcj⟩
    · exfalso
      rcases hcR with ⟨_, h0⟩ | ⟨n', h⟩
      · omega
      · rw [hcg] at h; cases h
    · rcases hcR with ⟨h, _⟩ | ⟨n', h⟩
      · rw [hcj] at h; cases h
      · rw [hcj] at h ⊢
        injection h with _ h2
        rw [h2]
end

-- lemma module LinStableAdvOf
section
theorem linstable_advance_of {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (g : dagStore)
    (hG : th.hasGenesis g = true)
    (hFG : ∀ (N : node) (R : ℕ), th.fromGenesis g N R = false)
    (hE : ∀ (N : node) (R : ℕ) (M : node) (K : ℕ), th.hasEdge g N R M K = true →
      th.hasVertex g N R = true ∧ th.hasVertex g M K = true ∧ K + 1 = R)
    (h_vertex_set_ext : ∀ (s t : vertexSet), (∀ (x : Vertex node), th.vertexMem x s = th.vertexMem x t) → s = t)
    (h_previous_round_congr : ∀ (g g' : dagStore) (v : Vertex node),
      th.subdagVertices g' v = th.subdagVertices g v → th.previousRound g' v = th.previousRound g v)
    (h_previous_candidates : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.previousCandidates g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
            (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨ ∃ n, x = Vertex.mk n (th.previousRound g v)))
    (h_remaining_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.remainingVertices g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          th.vertexMem x (th.subdagVertices g (th.chooseVertex (th.previousCandidates g v))) = false ∧ ¬x = v)
    (h_dag_advance_genesis : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ),
      th.hasGenesis (th.advanceDag g self r d) = th.hasGenesis g)
    (h_dag_advance_vertex : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ) (n : node) (k : ℕ),
      th.hasVertex (th.advanceDag g self r d) n k = true ↔ th.hasVertex g n k = true ∨ n = self ∧ k = r)
    (h_dag_advance_genesis_edges : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ) (n : node) (k : ℕ),
      th.hasGenesisEdge (th.advanceDag g self r d) n k = th.hasGenesisEdge g n k)
    (h_dag_advance_edge : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ) (n : node) (i : ℕ) (m : node) (j : ℕ),
      th.hasEdge (th.advanceDag g self r d) n i m j = true ↔
        th.hasEdge g n i m j = true ∨ n = self ∧ i = r ∧ j = r - 1 ∧ m ∈ d)
    (h_dag_advance_from_genesis : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ),
      (∀ (n : node) (k : ℕ), th.fromGenesis (th.advanceDag g self r d) n k = th.fromGenesis g n k) ∧
        th.genesisLoop (th.advanceDag g self r d) = th.genesisLoop g)
    (self : node) (r : ℕ) (d : Finset node) (hfresh : th.hasVertex g self r = false)
    (hcG : ∀ (v : Vertex node),
      (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
      ∀ (x : Vertex node),
      th.vertexMem x (th.subdagVertices g v) = true ↔
        Relation.ReflTransGen (fun p q =>
          (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
          (p = Vertex.genesis ∧
              (q = Vertex.genesis ∧ th.genesisLoop g = true ∨ ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
            ∃ n r, p = Vertex.mk n r ∧
              (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true))) v x)
    (hcG' : ∀ (v : Vertex node),
      (v = Vertex.genesis ∧ th.hasGenesis (th.advanceDag g self r d) = true ∨
        ∃ n r0, v = Vertex.mk n r0 ∧ th.hasVertex (th.advanceDag g self r d) n r0 = true) →
      ∀ (x : Vertex node),
      th.vertexMem x (th.subdagVertices (th.advanceDag g self r d) v) = true ↔
        Relation.ReflTransGen (fun p q =>
          (q = Vertex.genesis ∧ th.hasGenesis (th.advanceDag g self r d) = true ∨
            ∃ n r0, q = Vertex.mk n r0 ∧ th.hasVertex (th.advanceDag g self r d) n r0 = true) ∧
          (p = Vertex.genesis ∧
              (q = Vertex.genesis ∧ th.genesisLoop (th.advanceDag g self r d) = true ∨
                ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis (th.advanceDag g self r d) m k = true) ∨
            ∃ n r0, p = Vertex.mk n r0 ∧
              (q = Vertex.genesis ∧ th.hasGenesisEdge (th.advanceDag g self r d) n r0 = true ∨
                ∃ m k, q = Vertex.mk m k ∧ th.hasEdge (th.advanceDag g self r d) n r0 m k = true))) v x)
    (heq : ∀ n r, th.hasVertex g n r = true →
      th.linearValue g (Vertex.mk n r) =
        th.linearValue g (th.chooseVertex (th.previousCandidates g (Vertex.mk n r))) ++
          (th.orderValue (th.remainingVertices g (Vertex.mk n r)) ++ [Vertex.mk n r]))
    (heq' : ∀ n r0, th.hasVertex (th.advanceDag g self r d) n r0 = true →
      th.linearValue (th.advanceDag g self r d) (Vertex.mk n r0) =
        th.linearValue (th.advanceDag g self r d)
          (th.chooseVertex (th.previousCandidates (th.advanceDag g self r d) (Vertex.mk n r0))) ++
          (th.orderValue (th.remainingVertices (th.advanceDag g self r d) (Vertex.mk n r0)) ++ [Vertex.mk n r0]))
    (hgen : th.linearValue g Vertex.genesis = [])
    (hgen' : th.linearValue (th.advanceDag g self r d) Vertex.genesis = [])
    (hpl : ∀ n r, th.hasVertex g n r = true →
      th.chooseVertex (th.previousCandidates g (Vertex.mk n r)) = Vertex.genesis ∨
        ∃ k, 0 < k ∧ k < r ∧
          th.chooseVertex (th.previousCandidates g (Vertex.mk n r)) = Vertex.mk (th.leader k) k ∧
          th.hasVertex g (th.leader k) k = true)
    (n : node) (k : ℕ) (hv : th.hasVertex g n k = true) :
    th.linearValue (th.advanceDag g self r d) (Vertex.mk n k) = th.linearValue g (Vertex.mk n k) := by
  have hold : ∀ n k, th.hasVertex g n k = true → th.hasVertex (th.advanceDag g self r d) n k = true :=
    fun n k h => (h_dag_advance_vertex d g self r n k).2 (Or.inl h)
  have hvalid : ∀ v : Vertex node,
      (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
      (v = Vertex.genesis ∧ th.hasGenesis (th.advanceDag g self r d) = true ∨
        ∃ n r0, v = Vertex.mk n r0 ∧ th.hasVertex (th.advanceDag g self r d) n r0 = true) := by
    intro v hv
    rcases hv with ⟨h1, h2⟩ | ⟨n, k, h1, h2⟩
    · exact Or.inl ⟨h1, by rw [h_dag_advance_genesis]; exact h2⟩
    · exact Or.inr ⟨n, k, h1, hold n k h2⟩
  have hsubv : ∀ v : Vertex node,
      (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
      th.subdagVertices (th.advanceDag g self r d) v = th.subdagVertices g v := by
    intro v hv
    exact linstable_subdag_congr th h_vertex_set_ext g (th.advanceDag g self r d) _ _
      (fun v => v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true)
      hcG (fun v hv x => hcG' v (hvalid v hv) x)
      (fun p q hp h =>
        have hs := linstable_step_advance th g hG hFG hE h_dag_advance_genesis_edges h_dag_advance_edge
          h_dag_advance_from_genesis self r d hfresh p q hp h
        ⟨hs, hs.1⟩)
      (fun p q h => linstable_mono_advance th h_dag_advance_genesis h_dag_advance_vertex h_dag_advance_genesis_edges
        h_dag_advance_edge h_dag_advance_from_genesis g self r d p q h) v hv
  exact linstable_lin_congr th h_vertex_set_ext h_previous_candidates h_remaining_vertices g _ hold
    (fun n k h => hsubv _ (Or.inr ⟨n, k, rfl, h⟩)) (hsubv _ (Or.inl ⟨rfl, hG⟩))
    (fun n k h => h_previous_round_congr g _ _ (hsubv _ (Or.inr ⟨n, k, rfl, h⟩)))
    heq heq' hgen hgen' hpl k n hv
end

-- lemma module LinStableStartOf
section
theorem linstable_start_of {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (g : dagStore)
    (hG : th.hasGenesis g = true)
    (hFG : ∀ (N : node) (R : ℕ), th.fromGenesis g N R = false)
    (hE : ∀ (N : node) (R : ℕ) (M : node) (K : ℕ), th.hasEdge g N R M K = true →
      th.hasVertex g N R = true ∧ th.hasVertex g M K = true ∧ K + 1 = R)
    (h_vertex_set_ext : ∀ (s t : vertexSet), (∀ (x : Vertex node), th.vertexMem x s = th.vertexMem x t) → s = t)
    (h_previous_round_congr : ∀ (g g' : dagStore) (v : Vertex node),
      th.subdagVertices g' v = th.subdagVertices g v → th.previousRound g' v = th.previousRound g v)
    (h_previous_candidates : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.previousCandidates g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
            (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨ ∃ n, x = Vertex.mk n (th.previousRound g v)))
    (h_remaining_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.remainingVertices g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          th.vertexMem x (th.subdagVertices g (th.chooseVertex (th.previousCandidates g v))) = false ∧ ¬x = v)
    (h_dag_start_genesis : ∀ (g : dagStore) (self : node), th.hasGenesis (th.startDag g self) = th.hasGenesis g)
    (h_dag_start_vertex : ∀ (g : dagStore) (self n : node) (r : ℕ),
      th.hasVertex (th.startDag g self) n r = true ↔ th.hasVertex g n r = true ∨ n = self ∧ r = 1)
    (h_dag_start_edge : ∀ (g : dagStore) (self n : node) (r : ℕ),
      th.hasGenesisEdge (th.startDag g self) n r = true ↔ th.hasGenesisEdge g n r = true ∨ n = self ∧ r = 1)
    (h_dag_start_other_edges : ∀ (g : dagStore) (self n : node) (r : ℕ) (m : node) (k : ℕ),
      th.hasEdge (th.startDag g self) n r m k = th.hasEdge g n r m k)
    (h_dag_start_from_genesis : ∀ (g : dagStore) (self : node),
      (∀ (n : node) (r : ℕ), th.fromGenesis (th.startDag g self) n r = th.fromGenesis g n r) ∧
        th.genesisLoop (th.startDag g self) = th.genesisLoop g)
    (self : node) (hfresh : th.hasVertex g self 1 = false)
    (hcG : ∀ (v : Vertex node),
      (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
      ∀ (x : Vertex node),
      th.vertexMem x (th.subdagVertices g v) = true ↔
        Relation.ReflTransGen (fun p q =>
          (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
          (p = Vertex.genesis ∧
              (q = Vertex.genesis ∧ th.genesisLoop g = true ∨ ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
            ∃ n r, p = Vertex.mk n r ∧
              (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true))) v x)
    (hcG' : ∀ (v : Vertex node),
      (v = Vertex.genesis ∧ th.hasGenesis (th.startDag g self) = true ∨
        ∃ n r0, v = Vertex.mk n r0 ∧ th.hasVertex (th.startDag g self) n r0 = true) →
      ∀ (x : Vertex node),
      th.vertexMem x (th.subdagVertices (th.startDag g self) v) = true ↔
        Relation.ReflTransGen (fun p q =>
          (q = Vertex.genesis ∧ th.hasGenesis (th.startDag g self) = true ∨
            ∃ n r0, q = Vertex.mk n r0 ∧ th.hasVertex (th.startDag g self) n r0 = true) ∧
          (p = Vertex.genesis ∧
              (q = Vertex.genesis ∧ th.genesisLoop (th.startDag g self) = true ∨
                ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis (th.startDag g self) m k = true) ∨
            ∃ n r0, p = Vertex.mk n r0 ∧
              (q = Vertex.genesis ∧ th.hasGenesisEdge (th.startDag g self) n r0 = true ∨
                ∃ m k, q = Vertex.mk m k ∧ th.hasEdge (th.startDag g self) n r0 m k = true))) v x)
    (heq : ∀ n r, th.hasVertex g n r = true →
      th.linearValue g (Vertex.mk n r) =
        th.linearValue g (th.chooseVertex (th.previousCandidates g (Vertex.mk n r))) ++
          (th.orderValue (th.remainingVertices g (Vertex.mk n r)) ++ [Vertex.mk n r]))
    (heq' : ∀ n r0, th.hasVertex (th.startDag g self) n r0 = true →
      th.linearValue (th.startDag g self) (Vertex.mk n r0) =
        th.linearValue (th.startDag g self)
          (th.chooseVertex (th.previousCandidates (th.startDag g self) (Vertex.mk n r0))) ++
          (th.orderValue (th.remainingVertices (th.startDag g self) (Vertex.mk n r0)) ++ [Vertex.mk n r0]))
    (hgen : th.linearValue g Vertex.genesis = [])
    (hgen' : th.linearValue (th.startDag g self) Vertex.genesis = [])
    (hpl : ∀ n r, th.hasVertex g n r = true →
      th.chooseVertex (th.previousCandidates g (Vertex.mk n r)) = Vertex.genesis ∨
        ∃ k, 0 < k ∧ k < r ∧
          th.chooseVertex (th.previousCandidates g (Vertex.mk n r)) = Vertex.mk (th.leader k) k ∧
          th.hasVertex g (th.leader k) k = true)
    (n : node) (k : ℕ) (hv : th.hasVertex g n k = true) :
    th.linearValue (th.startDag g self) (Vertex.mk n k) = th.linearValue g (Vertex.mk n k) := by
  have hold : ∀ n k, th.hasVertex g n k = true → th.hasVertex (th.startDag g self) n k = true :=
    fun n k h => (h_dag_start_vertex g self n k).2 (Or.inl h)
  have hvalid : ∀ v : Vertex node,
      (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
      (v = Vertex.genesis ∧ th.hasGenesis (th.startDag g self) = true ∨
        ∃ n r0, v = Vertex.mk n r0 ∧ th.hasVertex (th.startDag g self) n r0 = true) := by
    intro v hv
    rcases hv with ⟨h1, h2⟩ | ⟨n, k, h1, h2⟩
    · exact Or.inl ⟨h1, by rw [h_dag_start_genesis]; exact h2⟩
    · exact Or.inr ⟨n, k, h1, hold n k h2⟩
  have hsubv : ∀ v : Vertex node,
      (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
      th.subdagVertices (th.startDag g self) v = th.subdagVertices g v := by
    intro v hv
    exact linstable_subdag_congr th h_vertex_set_ext g (th.startDag g self) _ _
      (fun v => v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true)
      hcG (fun v hv x => hcG' v (hvalid v hv) x)
      (fun p q hp h =>
        have hs := linstable_step_start th g hG hFG hE h_dag_start_edge h_dag_start_other_edges
          h_dag_start_from_genesis self hfresh p q hp h
        ⟨hs, hs.1⟩)
      (fun p q h => linstable_mono_start th h_dag_start_genesis h_dag_start_vertex h_dag_start_edge
        h_dag_start_other_edges h_dag_start_from_genesis g self p q h) v hv
  exact linstable_lin_congr th h_vertex_set_ext h_previous_candidates h_remaining_vertices g _ hold
    (fun n k h => hsubv _ (Or.inr ⟨n, k, rfl, h⟩)) (hsubv _ (Or.inl ⟨rfl, hG⟩))
    (fun n k h => h_previous_round_congr g _ _ (hsubv _ (Or.inr ⟨n, k, rfl, h⟩)))
    heq heq' hgen hgen' hpl k n hv
end

-- lemma module LinCoreLin
section
theorem linCore_order_exists {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_vertex_remove : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.removeVertex s y) = true ↔ th.vertexMem x s = true ∧ ¬x = y)
    (h_vertex_choice : ∀ (s : vertexSet) (x : Vertex node),
      th.vertexMem x s = true → th.vertexMem (th.chooseVertex s) s = true)
    (h_order_graph : ∀ (s : vertexSet) (q : List (Vertex node)),
      th.orderGraph s q = true ↔
        (∀ (x : Vertex node), th.vertexMem x s = false) ∧ q = [] ∨
          (∃ x, th.vertexMem x s = true) ∧
            ∃ earlierLog,
              th.orderGraph (th.removeVertex s (th.chooseVertex s)) earlierLog = true ∧
                q = earlierLog ++ [th.chooseVertex s]) :
    ∀ (n : ℕ) (F : Finset (Vertex node)), F.card ≤ n → ∀ s : vertexSet,
      (∀ x, th.vertexMem x s = true → x ∈ F) → ∃ q, th.orderGraph s q = true := by
  classical
  intro n
  induction n with
  | zero =>
    intro F hF s hs
    refine ⟨[], (h_order_graph s []).2 (Or.inl ⟨fun x => ?_, rfl⟩)⟩
    cases hx : th.vertexMem x s
    · rfl
    · have h1 := Finset.card_pos.2 ⟨x, hs x hx⟩
      omega
  | succ n ih =>
    intro F hF s hs
    by_cases hne : ∃ x, th.vertexMem x s = true
    · obtain ⟨x, hx⟩ := hne
      have hc := h_vertex_choice s x hx
      obtain ⟨q', hq'⟩ := ih (F.erase (th.chooseVertex s))
        (by have h1 := Finset.card_erase_of_mem (hs _ hc); omega)
        (th.removeVertex s (th.chooseVertex s)) (by
          intro y hy
          obtain ⟨hy1, hy2⟩ := (h_vertex_remove _ _ _).1 hy
          exact Finset.mem_erase.2 ⟨hy2, hs y hy1⟩)
      exact ⟨q' ++ [th.chooseVertex s], (h_order_graph s _).2 (Or.inr ⟨⟨x, hx⟩, q', hq', rfl⟩)⟩
    · refine ⟨[], (h_order_graph s []).2 (Or.inl ⟨fun x => ?_, rfl⟩)⟩
      cases hx : th.vertexMem x s
      · rfl
      · exact absurd ⟨x, hx⟩ hne

theorem linCore_lin_total {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (g : dagStore)
    (hG : th.hasGenesis g = true)
    (hFG : ∀ (N : node) (R : ℕ), th.fromGenesis g N R = false)
    (hGL : th.genesisLoop g = false)
    (hVR : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 1 ≤ R ∧ R ≤ th.maxR)
    (hGE : ∀ (N : node) (R : ℕ), th.hasGenesisEdge g N R = true → R = 1 ∧ th.hasVertex g N R = true)
    (hR1 : ∀ (N : node), th.hasVertex g N 1 = true → th.hasGenesisEdge g N 1 = true)
    (hE : ∀ (N : node) (R : ℕ) (M : node) (K : ℕ), th.hasEdge g N R M K = true →
      th.hasVertex g N R = true ∧ th.hasVertex g M K = true ∧ K + 1 = R)
    (hP : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 2 ≤ R → ∃ M, th.hasEdge g N R M (R - 1) = true)
    (h_AllNodesContainsEveryNode : ∀ (n : node), n ∈ th.allNodes)
    (h_vertex_set_ext : ∀ (s t : vertexSet), (∀ (x : Vertex node), th.vertexMem x s = th.vertexMem x t) → s = t)
    (h_vertex_empty : ∀ (x : Vertex node), th.vertexMem x th.emptyVertices = false)
    (h_vertex_insert : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.insertVertex s y) = true ↔ th.vertexMem x s = true ∨ x = y)
    (h_vertex_remove : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.removeVertex s y) = true ↔ th.vertexMem x s = true ∧ ¬x = y)
    (h_vertex_choice : ∀ (s : vertexSet) (x : Vertex node),
      th.vertexMem x s = true → th.vertexMem (th.chooseVertex s) s = true)
    (h_subdag_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = false →
        (th.vertexMem x (th.subdagVertices g v) = true ↔
          ∀ (s : vertexSet),
            th.vertexMem v s = true →
              (∀ (p q : Vertex node),
                  th.vertexMem p s = true →
                    (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) →
                      (p = Vertex.genesis ∧
                            (q = Vertex.genesis ∧ th.genesisLoop g = true ∨
                              ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
                          ∃ n r,
                            p = Vertex.mk n r ∧
                              (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                                ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)) →
                        th.vertexMem q s = true) →
                th.vertexMem x s = true))
    (h_previous_round : ∀ (g : dagStore) (v : Vertex node),
      (∀ (x x_1 : ℕ),
          (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) →
            x < x_1 →
              ∀ (x_2 : Vertex node),
                th.vertexMem x_2 (th.subdagVertices g v) = true →
                  (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
                    (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
                      (∀ (k x_3 : ℕ),
                          (v = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, v = Vertex.mk n x_3) →
                            k < x_3 →
                              ∀ (x_4 : Vertex node),
                                th.vertexMem x_4 (th.subdagVertices g v) = true →
                                  (x_4 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_4 = Vertex.mk (th.leader r) r) →
                                    (x_4 = Vertex.genesis ∧ k = 0 ∨ ∃ n, x_4 = Vertex.mk n k) → k ≤ x) →
                        (∃ bound,
                            (v = Vertex.genesis ∧ bound = 0 ∨ ∃ n, v = Vertex.mk n bound) ∧
                              th.previousRound g v < bound ∧
                                ∃ x,
                                  th.vertexMem x (th.subdagVertices g v) = true ∧
                                    (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
                                      (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨
                                        ∃ n, x = Vertex.mk n (th.previousRound g v))) ∧
                          ∀ (k x : ℕ),
                            (v = Vertex.genesis ∧ x = 0 ∨ ∃ n, v = Vertex.mk n x) →
                              k < x →
                                ∀ (x : Vertex node),
                                  th.vertexMem x (th.subdagVertices g v) = true →
                                    (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) →
                                      (x = Vertex.genesis ∧ k = 0 ∨ ∃ n, x = Vertex.mk n k) → k ≤ th.previousRound g v) ∧
        ((∀ (x x_1 : ℕ),
            (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) →
              x < x_1 →
                ∀ (x_2 : Vertex node),
                  th.vertexMem x_2 (th.subdagVertices g v) = true →
                    (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
                      (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
                        ∃ x_3 x_4,
                          (v = Vertex.genesis ∧ x_4 = 0 ∨ ∃ n, v = Vertex.mk n x_4) ∧
                            x_3 < x_4 ∧
                              ∃ x_5,
                                th.vertexMem x_5 (th.subdagVertices g v) = true ∧
                                  (x_5 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_5 = Vertex.mk (th.leader r) r) ∧
                                    (x_5 = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, x_5 = Vertex.mk n x_3) ∧ x < x_3) →
          th.previousRound g v = th.emptyMaximum))
    (h_previous_candidates : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.previousCandidates g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
            (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨ ∃ n, x = Vertex.mk n (th.previousRound g v)))
    (h_remaining_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.remainingVertices g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          th.vertexMem x (th.subdagVertices g (th.chooseVertex (th.previousCandidates g v))) = false ∧ ¬x = v)
    (h_order_graph : ∀ (s : vertexSet) (q : List (Vertex node)),
      th.orderGraph s q = true ↔
        (∀ (x : Vertex node), th.vertexMem x s = false) ∧ q = [] ∨
          (∃ x, th.vertexMem x s = true) ∧
            ∃ earlierLog,
              th.orderGraph (th.removeVertex s (th.chooseVertex s)) earlierLog = true ∧
                q = earlierLog ++ [th.chooseVertex s])
    (h_order_value : ∀ (s : vertexSet) (x : List (Vertex node)), th.orderGraph s x = true → th.orderGraph s (th.orderValue s) = true)
    (h_linear_graph : ∀ (g : dagStore) (v : Vertex node) (q : List (Vertex node)),
      th.linearGraph g v q = true ↔
        (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
          (v = Vertex.genesis ∧ q = [] ∨
            ¬v = Vertex.genesis ∧
              ∃ earlierLog,
                th.linearGraph g (th.chooseVertex (th.previousCandidates g v)) earlierLog = true ∧
                  ∃ x, th.orderGraph (th.remainingVertices g v) x = true ∧ q = earlierLog ++ (x ++ [v])))
    (h_linear_total : ∀ (g : dagStore),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            ∃ q, th.linearGraph g v q = true) →
        ∃ f,
          ∀ (v : Vertex node),
            (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
              th.linearAt g f v =
                if v = Vertex.genesis then []
                else
                  th.linearAt g f (th.chooseVertex (th.previousCandidates g v)) ++
                    (th.orderValue (th.remainingVertices g v) ++ [v]))
    (h_linear_select : ∀ (g : dagStore) (x : linearTable),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g x v =
              if v = Vertex.genesis then []
              else
                th.linearAt g x (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v])) →
        ∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g (th.chosenLinear g) v =
              if v = Vertex.genesis then []
              else
                th.linearAt g (th.chosenLinear g) (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v]))
    (h_linear_read : ∀ (g : dagStore) (v : Vertex node) (x : linearTable),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g x v =
              if v = Vertex.genesis then []
              else
                th.linearAt g x (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v])) →
        th.linearValue g v = th.linearAt g (th.chosenLinear g) v)
    (h_descendant_domain : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.descendantDomain g v) = true ↔
          (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∨ x = v))
    (h_descendant_children : ∀ (g : dagStore) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.childrenOfSet g s) = true ↔
          ∃ p,
            th.vertexMem p s = true ∧
              (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
                (p = Vertex.genesis ∧
                    (x = Vertex.genesis ∧ th.genesisLoop g = true ∨
                      ∃ m k, x = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
                  ∃ n r,
                    p = Vertex.mk n r ∧
                      (x = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                        ∃ m k, x = Vertex.mk m k ∧ th.hasEdge g n r m k = true))))
    (h_descendant_equation : ∀ (g : dagStore) (v : Vertex node) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
        (∀ (p : Vertex node), th.vertexMem p s = true → th.vertexMem p (th.descendantDomain g v) = true) →
          (th.vertexMem x (th.descendants g (th.descendantDomain g v) s) = true ↔
            (∃ p, th.vertexMem p s = true) ∧
              (th.vertexMem x (th.childrenOfSet g s) = true ∨
                th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.childrenOfSet g s)) = true)))
    (h_descendant_read : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.subdagVertices g v) = true ↔
          x = v ∨ th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.insertVertex th.emptyVertices v)) = true)) :
    ∃ f,
      ∀ (v : Vertex node),
        (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
          th.linearAt g f v =
            if v = Vertex.genesis then []
            else
              th.linearAt g f (th.chooseVertex (th.previousCandidates g v)) ++
                (th.orderValue (th.remainingVertices g v) ++ [v]) := by
  have SC := subdag_char th g hG hFG hGL hVR hGE hR1 hE hP h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty
    h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates
    h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read
    h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read
  have PL := prev_leader_char th g hG hFG hGL hVR hGE hR1 hE hP h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty
    h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates
    h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read
    h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read
  obtain ⟨U, hU⟩ := linCore_finite_universe th g hVR h_AllNodesContainsEveryNode
  have hord : ∀ n r, th.hasVertex g n r = true →
      ∃ x, th.orderGraph (th.remainingVertices g (Vertex.mk n r)) x = true := by
    intro n r hv
    apply linCore_order_exists th h_vertex_remove h_vertex_choice h_order_graph U.card U le_rfl
    intro x hx
    obtain ⟨hxS, _, _⟩ := (h_remaining_vertices g _ x).1 hx
    have h := (SC (Vertex.mk n r) (Or.inr ⟨n, r, rfl, hv⟩) x).1 hxS
    cases h with
    | refl => exact hU _ (Or.inr ⟨n, r, rfl, hv⟩)
    | tail _ hbc => exact hU _ hbc.1
  have hgen : ∃ q, th.linearGraph g Vertex.genesis q = true :=
    ⟨[], (h_linear_graph g _ _).2 ⟨Or.inl ⟨rfl, hG⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
  have hnode : ∀ r n, th.hasVertex g n r = true → ∃ q, th.linearGraph g (Vertex.mk n r) q = true := by
    intro r
    refine Nat.strong_induction_on r ?_
    intro r ih n hv
    have hprev : ∃ q, th.linearGraph g (th.chooseVertex (th.previousCandidates g (Vertex.mk n r))) q = true := by
      rcases (PL n r hv).1 with h | ⟨k, _, hkr, hck, hkv⟩
      · rw [h]; exact hgen
      · rw [hck]; exact ih k hkr _ hkv
    obtain ⟨e, he⟩ := hprev
    obtain ⟨x, hx⟩ := hord n r hv
    have hne : ¬ (Vertex.mk n r : Vertex node) = Vertex.genesis := fun h => by cases h
    exact ⟨e ++ (x ++ [Vertex.mk n r]),
      (h_linear_graph g _ _).2 ⟨Or.inr ⟨n, r, rfl, hv⟩, Or.inr ⟨hne, e, he, x, hx, rfl⟩⟩⟩
  apply h_linear_total g
  rintro w (⟨rfl, _⟩ | ⟨n, r, rfl, hv⟩)
  · exact hgen
  · exact hnode r n hv
end

-- lemma module LinCore
section
theorem lin_genesis {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (g : dagStore)
    (hG : th.hasGenesis g = true)
    (hFG : ∀ (N : node) (R : ℕ), th.fromGenesis g N R = false)
    (hGL : th.genesisLoop g = false)
    (hVR : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 1 ≤ R ∧ R ≤ th.maxR)
    (hGE : ∀ (N : node) (R : ℕ), th.hasGenesisEdge g N R = true → R = 1 ∧ th.hasVertex g N R = true)
    (hR1 : ∀ (N : node), th.hasVertex g N 1 = true → th.hasGenesisEdge g N 1 = true)
    (hE : ∀ (N : node) (R : ℕ) (M : node) (K : ℕ), th.hasEdge g N R M K = true →
      th.hasVertex g N R = true ∧ th.hasVertex g M K = true ∧ K + 1 = R)
    (hP : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 2 ≤ R → ∃ M, th.hasEdge g N R M (R - 1) = true)
    (h_AllNodesContainsEveryNode : ∀ (n : node), n ∈ th.allNodes)
    (h_vertex_set_ext : ∀ (s t : vertexSet), (∀ (x : Vertex node), th.vertexMem x s = th.vertexMem x t) → s = t)
    (h_vertex_empty : ∀ (x : Vertex node), th.vertexMem x th.emptyVertices = false)
    (h_vertex_insert : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.insertVertex s y) = true ↔ th.vertexMem x s = true ∨ x = y)
    (h_vertex_remove : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.removeVertex s y) = true ↔ th.vertexMem x s = true ∧ ¬x = y)
    (h_vertex_choice : ∀ (s : vertexSet) (x : Vertex node),
      th.vertexMem x s = true → th.vertexMem (th.chooseVertex s) s = true)
    (h_subdag_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = false →
        (th.vertexMem x (th.subdagVertices g v) = true ↔
          ∀ (s : vertexSet),
            th.vertexMem v s = true →
              (∀ (p q : Vertex node),
                  th.vertexMem p s = true →
                    (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) →
                      (p = Vertex.genesis ∧
                            (q = Vertex.genesis ∧ th.genesisLoop g = true ∨
                              ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
                          ∃ n r,
                            p = Vertex.mk n r ∧
                              (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                                ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)) →
                        th.vertexMem q s = true) →
                th.vertexMem x s = true))
    (h_previous_round : ∀ (g : dagStore) (v : Vertex node),
      (∀ (x x_1 : ℕ),
          (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) →
            x < x_1 →
              ∀ (x_2 : Vertex node),
                th.vertexMem x_2 (th.subdagVertices g v) = true →
                  (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
                    (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
                      (∀ (k x_3 : ℕ),
                          (v = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, v = Vertex.mk n x_3) →
                            k < x_3 →
                              ∀ (x_4 : Vertex node),
                                th.vertexMem x_4 (th.subdagVertices g v) = true →
                                  (x_4 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_4 = Vertex.mk (th.leader r) r) →
                                    (x_4 = Vertex.genesis ∧ k = 0 ∨ ∃ n, x_4 = Vertex.mk n k) → k ≤ x) →
                        (∃ bound,
                            (v = Vertex.genesis ∧ bound = 0 ∨ ∃ n, v = Vertex.mk n bound) ∧
                              th.previousRound g v < bound ∧
                                ∃ x,
                                  th.vertexMem x (th.subdagVertices g v) = true ∧
                                    (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
                                      (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨
                                        ∃ n, x = Vertex.mk n (th.previousRound g v))) ∧
                          ∀ (k x : ℕ),
                            (v = Vertex.genesis ∧ x = 0 ∨ ∃ n, v = Vertex.mk n x) →
                              k < x →
                                ∀ (x : Vertex node),
                                  th.vertexMem x (th.subdagVertices g v) = true →
                                    (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) →
                                      (x = Vertex.genesis ∧ k = 0 ∨ ∃ n, x = Vertex.mk n k) → k ≤ th.previousRound g v) ∧
        ((∀ (x x_1 : ℕ),
            (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) →
              x < x_1 →
                ∀ (x_2 : Vertex node),
                  th.vertexMem x_2 (th.subdagVertices g v) = true →
                    (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
                      (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
                        ∃ x_3 x_4,
                          (v = Vertex.genesis ∧ x_4 = 0 ∨ ∃ n, v = Vertex.mk n x_4) ∧
                            x_3 < x_4 ∧
                              ∃ x_5,
                                th.vertexMem x_5 (th.subdagVertices g v) = true ∧
                                  (x_5 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_5 = Vertex.mk (th.leader r) r) ∧
                                    (x_5 = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, x_5 = Vertex.mk n x_3) ∧ x < x_3) →
          th.previousRound g v = th.emptyMaximum))
    (h_previous_candidates : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.previousCandidates g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
            (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨ ∃ n, x = Vertex.mk n (th.previousRound g v)))
    (h_remaining_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.remainingVertices g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          th.vertexMem x (th.subdagVertices g (th.chooseVertex (th.previousCandidates g v))) = false ∧ ¬x = v)
    (h_order_graph : ∀ (s : vertexSet) (q : List (Vertex node)),
      th.orderGraph s q = true ↔
        (∀ (x : Vertex node), th.vertexMem x s = false) ∧ q = [] ∨
          (∃ x, th.vertexMem x s = true) ∧
            ∃ earlierLog,
              th.orderGraph (th.removeVertex s (th.chooseVertex s)) earlierLog = true ∧
                q = earlierLog ++ [th.chooseVertex s])
    (h_order_value : ∀ (s : vertexSet) (x : List (Vertex node)), th.orderGraph s x = true → th.orderGraph s (th.orderValue s) = true)
    (h_linear_graph : ∀ (g : dagStore) (v : Vertex node) (q : List (Vertex node)),
      th.linearGraph g v q = true ↔
        (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
          (v = Vertex.genesis ∧ q = [] ∨
            ¬v = Vertex.genesis ∧
              ∃ earlierLog,
                th.linearGraph g (th.chooseVertex (th.previousCandidates g v)) earlierLog = true ∧
                  ∃ x, th.orderGraph (th.remainingVertices g v) x = true ∧ q = earlierLog ++ (x ++ [v])))
    (h_linear_total : ∀ (g : dagStore),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            ∃ q, th.linearGraph g v q = true) →
        ∃ f,
          ∀ (v : Vertex node),
            (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
              th.linearAt g f v =
                if v = Vertex.genesis then []
                else
                  th.linearAt g f (th.chooseVertex (th.previousCandidates g v)) ++
                    (th.orderValue (th.remainingVertices g v) ++ [v]))
    (h_linear_select : ∀ (g : dagStore) (x : linearTable),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g x v =
              if v = Vertex.genesis then []
              else
                th.linearAt g x (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v])) →
        ∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g (th.chosenLinear g) v =
              if v = Vertex.genesis then []
              else
                th.linearAt g (th.chosenLinear g) (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v]))
    (h_linear_read : ∀ (g : dagStore) (v : Vertex node) (x : linearTable),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g x v =
              if v = Vertex.genesis then []
              else
                th.linearAt g x (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v])) →
        th.linearValue g v = th.linearAt g (th.chosenLinear g) v)
    (h_descendant_domain : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.descendantDomain g v) = true ↔
          (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∨ x = v))
    (h_descendant_children : ∀ (g : dagStore) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.childrenOfSet g s) = true ↔
          ∃ p,
            th.vertexMem p s = true ∧
              (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
                (p = Vertex.genesis ∧
                    (x = Vertex.genesis ∧ th.genesisLoop g = true ∨
                      ∃ m k, x = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
                  ∃ n r,
                    p = Vertex.mk n r ∧
                      (x = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                        ∃ m k, x = Vertex.mk m k ∧ th.hasEdge g n r m k = true))))
    (h_descendant_equation : ∀ (g : dagStore) (v : Vertex node) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
        (∀ (p : Vertex node), th.vertexMem p s = true → th.vertexMem p (th.descendantDomain g v) = true) →
          (th.vertexMem x (th.descendants g (th.descendantDomain g v) s) = true ↔
            (∃ p, th.vertexMem p s = true) ∧
              (th.vertexMem x (th.childrenOfSet g s) = true ∨
                th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.childrenOfSet g s)) = true)))
    (h_descendant_read : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.subdagVertices g v) = true ↔
          x = v ∨ th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.insertVertex th.emptyVertices v)) = true)) :
    th.linearValue g Vertex.genesis = [] := by
  obtain ⟨f, hf⟩ := linCore_lin_total th g hG hFG hGL hVR hGE hR1 hE hP h_AllNodesContainsEveryNode h_vertex_set_ext
    h_vertex_empty h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round
    h_previous_candidates h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total
    h_linear_select h_linear_read h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read
  rw [h_linear_read g Vertex.genesis f hf, h_linear_select g f hf Vertex.genesis (Or.inl ⟨rfl, hG⟩), if_pos rfl]

theorem lin_eq {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (g : dagStore)
    (hG : th.hasGenesis g = true)
    (hFG : ∀ (N : node) (R : ℕ), th.fromGenesis g N R = false)
    (hGL : th.genesisLoop g = false)
    (hVR : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 1 ≤ R ∧ R ≤ th.maxR)
    (hGE : ∀ (N : node) (R : ℕ), th.hasGenesisEdge g N R = true → R = 1 ∧ th.hasVertex g N R = true)
    (hR1 : ∀ (N : node), th.hasVertex g N 1 = true → th.hasGenesisEdge g N 1 = true)
    (hE : ∀ (N : node) (R : ℕ) (M : node) (K : ℕ), th.hasEdge g N R M K = true →
      th.hasVertex g N R = true ∧ th.hasVertex g M K = true ∧ K + 1 = R)
    (hP : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 2 ≤ R → ∃ M, th.hasEdge g N R M (R - 1) = true)
    (h_AllNodesContainsEveryNode : ∀ (n : node), n ∈ th.allNodes)
    (h_vertex_set_ext : ∀ (s t : vertexSet), (∀ (x : Vertex node), th.vertexMem x s = th.vertexMem x t) → s = t)
    (h_vertex_empty : ∀ (x : Vertex node), th.vertexMem x th.emptyVertices = false)
    (h_vertex_insert : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.insertVertex s y) = true ↔ th.vertexMem x s = true ∨ x = y)
    (h_vertex_remove : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.removeVertex s y) = true ↔ th.vertexMem x s = true ∧ ¬x = y)
    (h_vertex_choice : ∀ (s : vertexSet) (x : Vertex node),
      th.vertexMem x s = true → th.vertexMem (th.chooseVertex s) s = true)
    (h_subdag_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = false →
        (th.vertexMem x (th.subdagVertices g v) = true ↔
          ∀ (s : vertexSet),
            th.vertexMem v s = true →
              (∀ (p q : Vertex node),
                  th.vertexMem p s = true →
                    (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) →
                      (p = Vertex.genesis ∧
                            (q = Vertex.genesis ∧ th.genesisLoop g = true ∨
                              ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
                          ∃ n r,
                            p = Vertex.mk n r ∧
                              (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                                ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)) →
                        th.vertexMem q s = true) →
                th.vertexMem x s = true))
    (h_previous_round : ∀ (g : dagStore) (v : Vertex node),
      (∀ (x x_1 : ℕ),
          (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) →
            x < x_1 →
              ∀ (x_2 : Vertex node),
                th.vertexMem x_2 (th.subdagVertices g v) = true →
                  (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
                    (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
                      (∀ (k x_3 : ℕ),
                          (v = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, v = Vertex.mk n x_3) →
                            k < x_3 →
                              ∀ (x_4 : Vertex node),
                                th.vertexMem x_4 (th.subdagVertices g v) = true →
                                  (x_4 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_4 = Vertex.mk (th.leader r) r) →
                                    (x_4 = Vertex.genesis ∧ k = 0 ∨ ∃ n, x_4 = Vertex.mk n k) → k ≤ x) →
                        (∃ bound,
                            (v = Vertex.genesis ∧ bound = 0 ∨ ∃ n, v = Vertex.mk n bound) ∧
                              th.previousRound g v < bound ∧
                                ∃ x,
                                  th.vertexMem x (th.subdagVertices g v) = true ∧
                                    (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
                                      (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨
                                        ∃ n, x = Vertex.mk n (th.previousRound g v))) ∧
                          ∀ (k x : ℕ),
                            (v = Vertex.genesis ∧ x = 0 ∨ ∃ n, v = Vertex.mk n x) →
                              k < x →
                                ∀ (x : Vertex node),
                                  th.vertexMem x (th.subdagVertices g v) = true →
                                    (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) →
                                      (x = Vertex.genesis ∧ k = 0 ∨ ∃ n, x = Vertex.mk n k) → k ≤ th.previousRound g v) ∧
        ((∀ (x x_1 : ℕ),
            (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) →
              x < x_1 →
                ∀ (x_2 : Vertex node),
                  th.vertexMem x_2 (th.subdagVertices g v) = true →
                    (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
                      (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
                        ∃ x_3 x_4,
                          (v = Vertex.genesis ∧ x_4 = 0 ∨ ∃ n, v = Vertex.mk n x_4) ∧
                            x_3 < x_4 ∧
                              ∃ x_5,
                                th.vertexMem x_5 (th.subdagVertices g v) = true ∧
                                  (x_5 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_5 = Vertex.mk (th.leader r) r) ∧
                                    (x_5 = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, x_5 = Vertex.mk n x_3) ∧ x < x_3) →
          th.previousRound g v = th.emptyMaximum))
    (h_previous_candidates : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.previousCandidates g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
            (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨ ∃ n, x = Vertex.mk n (th.previousRound g v)))
    (h_remaining_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.remainingVertices g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          th.vertexMem x (th.subdagVertices g (th.chooseVertex (th.previousCandidates g v))) = false ∧ ¬x = v)
    (h_order_graph : ∀ (s : vertexSet) (q : List (Vertex node)),
      th.orderGraph s q = true ↔
        (∀ (x : Vertex node), th.vertexMem x s = false) ∧ q = [] ∨
          (∃ x, th.vertexMem x s = true) ∧
            ∃ earlierLog,
              th.orderGraph (th.removeVertex s (th.chooseVertex s)) earlierLog = true ∧
                q = earlierLog ++ [th.chooseVertex s])
    (h_order_value : ∀ (s : vertexSet) (x : List (Vertex node)), th.orderGraph s x = true → th.orderGraph s (th.orderValue s) = true)
    (h_linear_graph : ∀ (g : dagStore) (v : Vertex node) (q : List (Vertex node)),
      th.linearGraph g v q = true ↔
        (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
          (v = Vertex.genesis ∧ q = [] ∨
            ¬v = Vertex.genesis ∧
              ∃ earlierLog,
                th.linearGraph g (th.chooseVertex (th.previousCandidates g v)) earlierLog = true ∧
                  ∃ x, th.orderGraph (th.remainingVertices g v) x = true ∧ q = earlierLog ++ (x ++ [v])))
    (h_linear_total : ∀ (g : dagStore),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            ∃ q, th.linearGraph g v q = true) →
        ∃ f,
          ∀ (v : Vertex node),
            (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
              th.linearAt g f v =
                if v = Vertex.genesis then []
                else
                  th.linearAt g f (th.chooseVertex (th.previousCandidates g v)) ++
                    (th.orderValue (th.remainingVertices g v) ++ [v]))
    (h_linear_select : ∀ (g : dagStore) (x : linearTable),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g x v =
              if v = Vertex.genesis then []
              else
                th.linearAt g x (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v])) →
        ∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g (th.chosenLinear g) v =
              if v = Vertex.genesis then []
              else
                th.linearAt g (th.chosenLinear g) (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v]))
    (h_linear_read : ∀ (g : dagStore) (v : Vertex node) (x : linearTable),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g x v =
              if v = Vertex.genesis then []
              else
                th.linearAt g x (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v])) →
        th.linearValue g v = th.linearAt g (th.chosenLinear g) v)
    (h_descendant_domain : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.descendantDomain g v) = true ↔
          (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∨ x = v))
    (h_descendant_children : ∀ (g : dagStore) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.childrenOfSet g s) = true ↔
          ∃ p,
            th.vertexMem p s = true ∧
              (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
                (p = Vertex.genesis ∧
                    (x = Vertex.genesis ∧ th.genesisLoop g = true ∨
                      ∃ m k, x = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
                  ∃ n r,
                    p = Vertex.mk n r ∧
                      (x = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                        ∃ m k, x = Vertex.mk m k ∧ th.hasEdge g n r m k = true))))
    (h_descendant_equation : ∀ (g : dagStore) (v : Vertex node) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
        (∀ (p : Vertex node), th.vertexMem p s = true → th.vertexMem p (th.descendantDomain g v) = true) →
          (th.vertexMem x (th.descendants g (th.descendantDomain g v) s) = true ↔
            (∃ p, th.vertexMem p s = true) ∧
              (th.vertexMem x (th.childrenOfSet g s) = true ∨
                th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.childrenOfSet g s)) = true)))
    (h_descendant_read : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.subdagVertices g v) = true ↔
          x = v ∨ th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.insertVertex th.emptyVertices v)) = true))
    (n : node) (r : ℕ)
    (hv : th.hasVertex g n r = true) :
    th.linearValue g (Vertex.mk n r) =
      th.linearValue g (th.chooseVertex (th.previousCandidates g (Vertex.mk n r))) ++
        (th.orderValue (th.remainingVertices g (Vertex.mk n r)) ++ [Vertex.mk n r]) := by
  obtain ⟨f, hf⟩ := linCore_lin_total th g hG hFG hGL hVR hGE hR1 hE hP h_AllNodesContainsEveryNode h_vertex_set_ext
    h_vertex_empty h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round
    h_previous_candidates h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total
    h_linear_select h_linear_read h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read
  have hne : ¬ (Vertex.mk n r : Vertex node) = Vertex.genesis := fun h => by cases h
  rw [h_linear_read g (Vertex.mk n r) f hf,
    h_linear_read g (th.chooseVertex (th.previousCandidates g (Vertex.mk n r))) f hf,
    h_linear_select g f hf (Vertex.mk n r) (Or.inr ⟨n, r, rfl, hv⟩), if_neg hne]
end

-- lemma module LinStable
section
theorem lin_stable_start {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (g : dagStore)
    (hG : th.hasGenesis g = true)
    (hFG : ∀ (N : node) (R : ℕ), th.fromGenesis g N R = false)
    (hGL : th.genesisLoop g = false)
    (hVR : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 1 ≤ R ∧ R ≤ th.maxR)
    (hGE : ∀ (N : node) (R : ℕ), th.hasGenesisEdge g N R = true → R = 1 ∧ th.hasVertex g N R = true)
    (hR1 : ∀ (N : node), th.hasVertex g N 1 = true → th.hasGenesisEdge g N 1 = true)
    (hE : ∀ (N : node) (R : ℕ) (M : node) (K : ℕ), th.hasEdge g N R M K = true →
      th.hasVertex g N R = true ∧ th.hasVertex g M K = true ∧ K + 1 = R)
    (hP : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 2 ≤ R → ∃ M, th.hasEdge g N R M (R - 1) = true)
    (h_AllNodesContainsEveryNode : ∀ (n : node), n ∈ th.allNodes)
    (h_vertex_set_ext : ∀ (s t : vertexSet), (∀ (x : Vertex node), th.vertexMem x s = th.vertexMem x t) → s = t)
    (h_vertex_empty : ∀ (x : Vertex node), th.vertexMem x th.emptyVertices = false)
    (h_vertex_insert : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.insertVertex s y) = true ↔ th.vertexMem x s = true ∨ x = y)
    (h_vertex_remove : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.removeVertex s y) = true ↔ th.vertexMem x s = true ∧ ¬x = y)
    (h_vertex_choice : ∀ (s : vertexSet) (x : Vertex node),
      th.vertexMem x s = true → th.vertexMem (th.chooseVertex s) s = true)
    (h_subdag_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = false →
        (th.vertexMem x (th.subdagVertices g v) = true ↔
          ∀ (s : vertexSet),
            th.vertexMem v s = true →
              (∀ (p q : Vertex node),
                  th.vertexMem p s = true →
                    (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) →
                      (p = Vertex.genesis ∧
                            (q = Vertex.genesis ∧ th.genesisLoop g = true ∨
                              ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
                          ∃ n r,
                            p = Vertex.mk n r ∧
                              (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                                ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)) →
                        th.vertexMem q s = true) →
                th.vertexMem x s = true))
    (h_previous_round : ∀ (g : dagStore) (v : Vertex node),
      (∀ (x x_1 : ℕ),
          (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) →
            x < x_1 →
              ∀ (x_2 : Vertex node),
                th.vertexMem x_2 (th.subdagVertices g v) = true →
                  (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
                    (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
                      (∀ (k x_3 : ℕ),
                          (v = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, v = Vertex.mk n x_3) →
                            k < x_3 →
                              ∀ (x_4 : Vertex node),
                                th.vertexMem x_4 (th.subdagVertices g v) = true →
                                  (x_4 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_4 = Vertex.mk (th.leader r) r) →
                                    (x_4 = Vertex.genesis ∧ k = 0 ∨ ∃ n, x_4 = Vertex.mk n k) → k ≤ x) →
                        (∃ bound,
                            (v = Vertex.genesis ∧ bound = 0 ∨ ∃ n, v = Vertex.mk n bound) ∧
                              th.previousRound g v < bound ∧
                                ∃ x,
                                  th.vertexMem x (th.subdagVertices g v) = true ∧
                                    (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
                                      (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨
                                        ∃ n, x = Vertex.mk n (th.previousRound g v))) ∧
                          ∀ (k x : ℕ),
                            (v = Vertex.genesis ∧ x = 0 ∨ ∃ n, v = Vertex.mk n x) →
                              k < x →
                                ∀ (x : Vertex node),
                                  th.vertexMem x (th.subdagVertices g v) = true →
                                    (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) →
                                      (x = Vertex.genesis ∧ k = 0 ∨ ∃ n, x = Vertex.mk n k) → k ≤ th.previousRound g v) ∧
        ((∀ (x x_1 : ℕ),
            (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) →
              x < x_1 →
                ∀ (x_2 : Vertex node),
                  th.vertexMem x_2 (th.subdagVertices g v) = true →
                    (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
                      (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
                        ∃ x_3 x_4,
                          (v = Vertex.genesis ∧ x_4 = 0 ∨ ∃ n, v = Vertex.mk n x_4) ∧
                            x_3 < x_4 ∧
                              ∃ x_5,
                                th.vertexMem x_5 (th.subdagVertices g v) = true ∧
                                  (x_5 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_5 = Vertex.mk (th.leader r) r) ∧
                                    (x_5 = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, x_5 = Vertex.mk n x_3) ∧ x < x_3) →
          th.previousRound g v = th.emptyMaximum))
    (h_previous_candidates : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.previousCandidates g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
            (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨ ∃ n, x = Vertex.mk n (th.previousRound g v)))
    (h_remaining_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.remainingVertices g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          th.vertexMem x (th.subdagVertices g (th.chooseVertex (th.previousCandidates g v))) = false ∧ ¬x = v)
    (h_order_graph : ∀ (s : vertexSet) (q : List (Vertex node)),
      th.orderGraph s q = true ↔
        (∀ (x : Vertex node), th.vertexMem x s = false) ∧ q = [] ∨
          (∃ x, th.vertexMem x s = true) ∧
            ∃ earlierLog,
              th.orderGraph (th.removeVertex s (th.chooseVertex s)) earlierLog = true ∧
                q = earlierLog ++ [th.chooseVertex s])
    (h_order_value : ∀ (s : vertexSet) (x : List (Vertex node)), th.orderGraph s x = true → th.orderGraph s (th.orderValue s) = true)
    (h_linear_graph : ∀ (g : dagStore) (v : Vertex node) (q : List (Vertex node)),
      th.linearGraph g v q = true ↔
        (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
          (v = Vertex.genesis ∧ q = [] ∨
            ¬v = Vertex.genesis ∧
              ∃ earlierLog,
                th.linearGraph g (th.chooseVertex (th.previousCandidates g v)) earlierLog = true ∧
                  ∃ x, th.orderGraph (th.remainingVertices g v) x = true ∧ q = earlierLog ++ (x ++ [v])))
    (h_linear_total : ∀ (g : dagStore),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            ∃ q, th.linearGraph g v q = true) →
        ∃ f,
          ∀ (v : Vertex node),
            (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
              th.linearAt g f v =
                if v = Vertex.genesis then []
                else
                  th.linearAt g f (th.chooseVertex (th.previousCandidates g v)) ++
                    (th.orderValue (th.remainingVertices g v) ++ [v]))
    (h_linear_select : ∀ (g : dagStore) (x : linearTable),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g x v =
              if v = Vertex.genesis then []
              else
                th.linearAt g x (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v])) →
        ∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g (th.chosenLinear g) v =
              if v = Vertex.genesis then []
              else
                th.linearAt g (th.chosenLinear g) (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v]))
    (h_linear_read : ∀ (g : dagStore) (v : Vertex node) (x : linearTable),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g x v =
              if v = Vertex.genesis then []
              else
                th.linearAt g x (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v])) →
        th.linearValue g v = th.linearAt g (th.chosenLinear g) v)
    (h_descendant_domain : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.descendantDomain g v) = true ↔
          (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∨ x = v))
    (h_descendant_children : ∀ (g : dagStore) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.childrenOfSet g s) = true ↔
          ∃ p,
            th.vertexMem p s = true ∧
              (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
                (p = Vertex.genesis ∧
                    (x = Vertex.genesis ∧ th.genesisLoop g = true ∨
                      ∃ m k, x = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
                  ∃ n r,
                    p = Vertex.mk n r ∧
                      (x = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                        ∃ m k, x = Vertex.mk m k ∧ th.hasEdge g n r m k = true))))
    (h_descendant_equation : ∀ (g : dagStore) (v : Vertex node) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
        (∀ (p : Vertex node), th.vertexMem p s = true → th.vertexMem p (th.descendantDomain g v) = true) →
          (th.vertexMem x (th.descendants g (th.descendantDomain g v) s) = true ↔
            (∃ p, th.vertexMem p s = true) ∧
              (th.vertexMem x (th.childrenOfSet g s) = true ∨
                th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.childrenOfSet g s)) = true)))
    (h_descendant_read : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.subdagVertices g v) = true ↔
          x = v ∨ th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.insertVertex th.emptyVertices v)) = true))
    (h_dag_start_genesis : ∀ (g : dagStore) (self : node), th.hasGenesis (th.startDag g self) = th.hasGenesis g)
    (h_dag_start_vertex : ∀ (g : dagStore) (self n : node) (r : ℕ),
      th.hasVertex (th.startDag g self) n r = true ↔ th.hasVertex g n r = true ∨ n = self ∧ r = 1)
    (h_dag_start_edge : ∀ (g : dagStore) (self n : node) (r : ℕ),
      th.hasGenesisEdge (th.startDag g self) n r = true ↔ th.hasGenesisEdge g n r = true ∨ n = self ∧ r = 1)
    (h_dag_start_other_edges : ∀ (g : dagStore) (self n : node) (r : ℕ) (m : node) (k : ℕ),
      th.hasEdge (th.startDag g self) n r m k = th.hasEdge g n r m k)
    (h_dag_start_from_genesis : ∀ (g : dagStore) (self : node),
      (∀ (n : node) (r : ℕ), th.fromGenesis (th.startDag g self) n r = th.fromGenesis g n r) ∧
        th.genesisLoop (th.startDag g self) = th.genesisLoop g)
    (self : node)
    (hfresh : th.hasVertex g self 1 = false) (n : node) (k : ℕ) (hv : th.hasVertex g n k = true) :
    th.linearValue (th.startDag g self) (Vertex.mk n k) = th.linearValue g (Vertex.mk n k) := by
  have hmax : 1 ≤ th.maxR := by
    have := hVR n k hv
    omega
  obtain ⟨hG', hFG', hGL', hVR', hGE', hR1', hE', hP'⟩ := linstable_wf_start th g hG hFG hGL hVR hGE hR1 hE hP
    h_dag_start_genesis h_dag_start_vertex h_dag_start_edge h_dag_start_other_edges h_dag_start_from_genesis
    self hmax
  exact linstable_start_of th g hG hFG hE h_vertex_set_ext
    (fun g1 g2 v hs => linstable_prevRound_congr th h_previous_round g1 g2 v hs)
    h_previous_candidates h_remaining_vertices
    h_dag_start_genesis h_dag_start_vertex h_dag_start_edge h_dag_start_other_edges h_dag_start_from_genesis
    self hfresh
    (subdag_char th g hG hFG hGL hVR hGE hR1 hE hP h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty
      h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates
      h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read
      h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read)
    (subdag_char th _ hG' hFG' hGL' hVR' hGE' hR1' hE' hP' h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty
      h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates
      h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read
      h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read)
    (lin_eq th g hG hFG hGL hVR hGE hR1 hE hP h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty
      h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates
      h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read
      h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read)
    (lin_eq th _ hG' hFG' hGL' hVR' hGE' hR1' hE' hP' h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty
      h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates
      h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read
      h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read)
    (lin_genesis th g hG hFG hGL hVR hGE hR1 hE hP h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty
      h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates
      h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read
      h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read)
    (lin_genesis th _ hG' hFG' hGL' hVR' hGE' hR1' hE' hP' h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty
      h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates
      h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read
      h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read)
    (fun n r hv => (prev_leader_char th g hG hFG hGL hVR hGE hR1 hE hP h_AllNodesContainsEveryNode h_vertex_set_ext
      h_vertex_empty h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round
      h_previous_candidates h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total
      h_linear_select h_linear_read h_descendant_domain h_descendant_children h_descendant_equation
      h_descendant_read n r hv).1) n k hv

theorem lin_stable_advance {node dagStore vertexSet linearTable : Type} [DecidableEq node] [Inhabited node]
    [Inhabited dagStore] [Inhabited vertexSet] [Inhabited linearTable]
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (g : dagStore)
    (hG : th.hasGenesis g = true)
    (hFG : ∀ (N : node) (R : ℕ), th.fromGenesis g N R = false)
    (hGL : th.genesisLoop g = false)
    (hVR : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 1 ≤ R ∧ R ≤ th.maxR)
    (hGE : ∀ (N : node) (R : ℕ), th.hasGenesisEdge g N R = true → R = 1 ∧ th.hasVertex g N R = true)
    (hR1 : ∀ (N : node), th.hasVertex g N 1 = true → th.hasGenesisEdge g N 1 = true)
    (hE : ∀ (N : node) (R : ℕ) (M : node) (K : ℕ), th.hasEdge g N R M K = true →
      th.hasVertex g N R = true ∧ th.hasVertex g M K = true ∧ K + 1 = R)
    (hP : ∀ (N : node) (R : ℕ), th.hasVertex g N R = true → 2 ≤ R → ∃ M, th.hasEdge g N R M (R - 1) = true)
    (h_AllNodesContainsEveryNode : ∀ (n : node), n ∈ th.allNodes)
    (h_vertex_set_ext : ∀ (s t : vertexSet), (∀ (x : Vertex node), th.vertexMem x s = th.vertexMem x t) → s = t)
    (h_vertex_empty : ∀ (x : Vertex node), th.vertexMem x th.emptyVertices = false)
    (h_vertex_insert : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.insertVertex s y) = true ↔ th.vertexMem x s = true ∨ x = y)
    (h_vertex_remove : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.removeVertex s y) = true ↔ th.vertexMem x s = true ∧ ¬x = y)
    (h_vertex_choice : ∀ (s : vertexSet) (x : Vertex node),
      th.vertexMem x s = true → th.vertexMem (th.chooseVertex s) s = true)
    (h_subdag_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = false →
        (th.vertexMem x (th.subdagVertices g v) = true ↔
          ∀ (s : vertexSet),
            th.vertexMem v s = true →
              (∀ (p q : Vertex node),
                  th.vertexMem p s = true →
                    (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) →
                      (p = Vertex.genesis ∧
                            (q = Vertex.genesis ∧ th.genesisLoop g = true ∨
                              ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
                          ∃ n r,
                            p = Vertex.mk n r ∧
                              (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                                ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)) →
                        th.vertexMem q s = true) →
                th.vertexMem x s = true))
    (h_previous_round : ∀ (g : dagStore) (v : Vertex node),
      (∀ (x x_1 : ℕ),
          (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) →
            x < x_1 →
              ∀ (x_2 : Vertex node),
                th.vertexMem x_2 (th.subdagVertices g v) = true →
                  (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
                    (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
                      (∀ (k x_3 : ℕ),
                          (v = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, v = Vertex.mk n x_3) →
                            k < x_3 →
                              ∀ (x_4 : Vertex node),
                                th.vertexMem x_4 (th.subdagVertices g v) = true →
                                  (x_4 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_4 = Vertex.mk (th.leader r) r) →
                                    (x_4 = Vertex.genesis ∧ k = 0 ∨ ∃ n, x_4 = Vertex.mk n k) → k ≤ x) →
                        (∃ bound,
                            (v = Vertex.genesis ∧ bound = 0 ∨ ∃ n, v = Vertex.mk n bound) ∧
                              th.previousRound g v < bound ∧
                                ∃ x,
                                  th.vertexMem x (th.subdagVertices g v) = true ∧
                                    (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
                                      (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨
                                        ∃ n, x = Vertex.mk n (th.previousRound g v))) ∧
                          ∀ (k x : ℕ),
                            (v = Vertex.genesis ∧ x = 0 ∨ ∃ n, v = Vertex.mk n x) →
                              k < x →
                                ∀ (x : Vertex node),
                                  th.vertexMem x (th.subdagVertices g v) = true →
                                    (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) →
                                      (x = Vertex.genesis ∧ k = 0 ∨ ∃ n, x = Vertex.mk n k) → k ≤ th.previousRound g v) ∧
        ((∀ (x x_1 : ℕ),
            (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) →
              x < x_1 →
                ∀ (x_2 : Vertex node),
                  th.vertexMem x_2 (th.subdagVertices g v) = true →
                    (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
                      (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
                        ∃ x_3 x_4,
                          (v = Vertex.genesis ∧ x_4 = 0 ∨ ∃ n, v = Vertex.mk n x_4) ∧
                            x_3 < x_4 ∧
                              ∃ x_5,
                                th.vertexMem x_5 (th.subdagVertices g v) = true ∧
                                  (x_5 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_5 = Vertex.mk (th.leader r) r) ∧
                                    (x_5 = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, x_5 = Vertex.mk n x_3) ∧ x < x_3) →
          th.previousRound g v = th.emptyMaximum))
    (h_previous_candidates : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.previousCandidates g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
            (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨ ∃ n, x = Vertex.mk n (th.previousRound g v)))
    (h_remaining_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.remainingVertices g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          th.vertexMem x (th.subdagVertices g (th.chooseVertex (th.previousCandidates g v))) = false ∧ ¬x = v)
    (h_order_graph : ∀ (s : vertexSet) (q : List (Vertex node)),
      th.orderGraph s q = true ↔
        (∀ (x : Vertex node), th.vertexMem x s = false) ∧ q = [] ∨
          (∃ x, th.vertexMem x s = true) ∧
            ∃ earlierLog,
              th.orderGraph (th.removeVertex s (th.chooseVertex s)) earlierLog = true ∧
                q = earlierLog ++ [th.chooseVertex s])
    (h_order_value : ∀ (s : vertexSet) (x : List (Vertex node)), th.orderGraph s x = true → th.orderGraph s (th.orderValue s) = true)
    (h_linear_graph : ∀ (g : dagStore) (v : Vertex node) (q : List (Vertex node)),
      th.linearGraph g v q = true ↔
        (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
          (v = Vertex.genesis ∧ q = [] ∨
            ¬v = Vertex.genesis ∧
              ∃ earlierLog,
                th.linearGraph g (th.chooseVertex (th.previousCandidates g v)) earlierLog = true ∧
                  ∃ x, th.orderGraph (th.remainingVertices g v) x = true ∧ q = earlierLog ++ (x ++ [v])))
    (h_linear_total : ∀ (g : dagStore),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            ∃ q, th.linearGraph g v q = true) →
        ∃ f,
          ∀ (v : Vertex node),
            (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
              th.linearAt g f v =
                if v = Vertex.genesis then []
                else
                  th.linearAt g f (th.chooseVertex (th.previousCandidates g v)) ++
                    (th.orderValue (th.remainingVertices g v) ++ [v]))
    (h_linear_select : ∀ (g : dagStore) (x : linearTable),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g x v =
              if v = Vertex.genesis then []
              else
                th.linearAt g x (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v])) →
        ∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g (th.chosenLinear g) v =
              if v = Vertex.genesis then []
              else
                th.linearAt g (th.chosenLinear g) (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v]))
    (h_linear_read : ∀ (g : dagStore) (v : Vertex node) (x : linearTable),
      (∀ (v : Vertex node),
          (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            th.linearAt g x v =
              if v = Vertex.genesis then []
              else
                th.linearAt g x (th.chooseVertex (th.previousCandidates g v)) ++
                  (th.orderValue (th.remainingVertices g v) ++ [v])) →
        th.linearValue g v = th.linearAt g (th.chosenLinear g) v)
    (h_descendant_domain : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.descendantDomain g v) = true ↔
          (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∨ x = v))
    (h_descendant_children : ∀ (g : dagStore) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.childrenOfSet g s) = true ↔
          ∃ p,
            th.vertexMem p s = true ∧
              (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
                (p = Vertex.genesis ∧
                    (x = Vertex.genesis ∧ th.genesisLoop g = true ∨
                      ∃ m k, x = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
                  ∃ n r,
                    p = Vertex.mk n r ∧
                      (x = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                        ∃ m k, x = Vertex.mk m k ∧ th.hasEdge g n r m k = true))))
    (h_descendant_equation : ∀ (g : dagStore) (v : Vertex node) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
        (∀ (p : Vertex node), th.vertexMem p s = true → th.vertexMem p (th.descendantDomain g v) = true) →
          (th.vertexMem x (th.descendants g (th.descendantDomain g v) s) = true ↔
            (∃ p, th.vertexMem p s = true) ∧
              (th.vertexMem x (th.childrenOfSet g s) = true ∨
                th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.childrenOfSet g s)) = true)))
    (h_descendant_read : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.subdagVertices g v) = true ↔
          x = v ∨ th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.insertVertex th.emptyVertices v)) = true))
    (h_dag_advance_genesis : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ),
      th.hasGenesis (th.advanceDag g self r d) = th.hasGenesis g)
    (h_dag_advance_vertex : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ) (n : node) (k : ℕ),
      th.hasVertex (th.advanceDag g self r d) n k = true ↔ th.hasVertex g n k = true ∨ n = self ∧ k = r)
    (h_dag_advance_genesis_edges : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ) (n : node) (k : ℕ),
      th.hasGenesisEdge (th.advanceDag g self r d) n k = th.hasGenesisEdge g n k)
    (h_dag_advance_edge : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ) (n : node) (i : ℕ) (m : node) (j : ℕ),
      th.hasEdge (th.advanceDag g self r d) n i m j = true ↔
        th.hasEdge g n i m j = true ∨ n = self ∧ i = r ∧ j = r - 1 ∧ m ∈ d)
    (h_dag_advance_from_genesis : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ),
      (∀ (n : node) (k : ℕ), th.fromGenesis (th.advanceDag g self r d) n k = th.fromGenesis g n k) ∧
        th.genesisLoop (th.advanceDag g self r d) = th.genesisLoop g)
    (self : node) (r : ℕ) (d : Finset node)
    (hfresh : th.hasVertex g self r = false) (hr2 : 2 ≤ r) (hrmax : r ≤ th.maxR)
    (hd : ∀ m ∈ d, th.hasVertex g m (r - 1) = true) (hdne : ∃ m, m ∈ d)
    (n : node) (k : ℕ) (hv : th.hasVertex g n k = true) :
    th.linearValue (th.advanceDag g self r d) (Vertex.mk n k) = th.linearValue g (Vertex.mk n k) := by
  obtain ⟨hG', hFG', hGL', hVR', hGE', hR1', hE', hP'⟩ := linstable_wf_advance th g hG hFG hGL hVR hGE hR1 hE hP
    h_dag_advance_genesis h_dag_advance_vertex h_dag_advance_genesis_edges h_dag_advance_edge
    h_dag_advance_from_genesis self r d hr2 hrmax hd hdne
  exact linstable_advance_of th g hG hFG hE h_vertex_set_ext
    (fun g1 g2 v hs => linstable_prevRound_congr th h_previous_round g1 g2 v hs)
    h_previous_candidates h_remaining_vertices
    h_dag_advance_genesis h_dag_advance_vertex h_dag_advance_genesis_edges h_dag_advance_edge
    h_dag_advance_from_genesis self r d hfresh
    (subdag_char th g hG hFG hGL hVR hGE hR1 hE hP h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty
      h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates
      h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read
      h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read)
    (subdag_char th _ hG' hFG' hGL' hVR' hGE' hR1' hE' hP' h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty
      h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates
      h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read
      h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read)
    (lin_eq th g hG hFG hGL hVR hGE hR1 hE hP h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty
      h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates
      h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read
      h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read)
    (lin_eq th _ hG' hFG' hGL' hVR' hGE' hR1' hE' hP' h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty
      h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates
      h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read
      h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read)
    (lin_genesis th g hG hFG hGL hVR hGE hR1 hE hP h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty
      h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates
      h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read
      h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read)
    (lin_genesis th _ hG' hFG' hGL' hVR' hGE' hR1' hE' hP' h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty
      h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates
      h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read
      h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read)
    (fun n r hv => (prev_leader_char th g hG hFG hGL hVR hGE hR1 hE hP h_AllNodesContainsEveryNode h_vertex_set_ext
      h_vertex_empty h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round
      h_previous_candidates h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total
      h_linear_select h_linear_read h_descendant_domain h_descendant_children h_descendant_equation
      h_descendant_read n r hv).1) n k hv
end

-- The build's draft invariant
-- ### DAG shape (representation)
invariant [genesis_present] hasGenesis graph
invariant [no_from_genesis] ∀ N R, ¬ fromGenesis graph N R
invariant [no_genesis_loop] ¬ genesisLoop graph
invariant [vertex_round_range] ∀ N R, hasVertex graph N R → 1 ≤ R ∧ R ≤ maxR
invariant [genesis_edge_round1] ∀ N R, hasGenesisEdge graph N R → R = 1 ∧ hasVertex graph N R
invariant [round1_genesis_edge] ∀ N, hasVertex graph N 1 → hasGenesisEdge graph N 1
invariant [edge_shape] ∀ N R M K, hasEdge graph N R M K →
  hasVertex graph N R ∧ hasVertex graph M K ∧ K + 1 = R

-- ### correct nodes' rounds
invariant [correct_vertex_le_round] ∀ N R, ¬ FinSet.mem N byz → hasVertex graph N R → R ≤ roundOf N
invariant [correct_round_vertex] ∀ N, ¬ FinSet.mem N byz → roundOf N ≠ 0 → hasVertex graph N (roundOf N)
invariant [correct_round_le_max] ∀ N, ¬ FinSet.mem N byz → roundOf N ≤ maxR

-- ### protocol argument
-- every vertex of round >= 2 has a quorum of parents in the previous round
invariant [parents_quorum] ∀ N R, hasVertex graph N R → 2 ≤ R →
  ∃ s : nset, isQuorum s ∧ ∀ M, FinSet.mem M s → hasEdge graph N R M (R - 1)
-- a leader vertex points to the previous leader vertex, or carries a no-vote quorum
invariant [leader_rule] ∀ R, 2 ≤ R → hasVertex graph (leader R) R →
  hasEdge graph (leader R) R (leader (R - 1)) (R - 1) ∨
  ∃ s : nset, isQuorum s ∧ ∀ N, FinSet.mem N s →
    (N = leader R ∨ (hasVertex graph N R ∧ ¬ hasEdge graph N R (leader (R - 1)) (R - 1)))
-- after GST a correct node's vertex points to a correct leader of the previous round
invariant [post_gst_votes] ∀ R M, 1 ≤ R → gst ≤ R → ¬ FinSet.mem (leader R) byz →
  ¬ FinSet.mem M byz → hasVertex graph M (R + 1) → hasEdge graph M (R + 1) (leader R) R
-- a correct node's log is empty or the linearization of a committed leader vertex
invariant [log_committed] ∀ N, ¬ FinSet.mem N byz → logOf N = [] ∨
  ∃ K, 1 ≤ K ∧ K + 2 ≤ roundOf N ∧
    (∃ s : nset, isQuorum s ∧ ∀ M, FinSet.mem M s → hasEdge graph M (K + 1) (leader K) K) ∧
    logOf N = linearValue graph (Vertex.mk (leader K) K)

-- ### derived facts
-- the linearization of a committed leader vertex is a prefix of that of any later leader vertex
invariant [committed_prefix] ∀ K1 K2, 1 ≤ K1 → K1 ≤ K2 →
  (∃ s : nset, isQuorum s ∧ ∀ M, FinSet.mem M s → hasEdge graph M (K1 + 1) (leader K1) K1) →
  hasVertex graph (leader K2) K2 →
  ∃ T : List (Vertex node),
    linearValue graph (Vertex.mk (leader K2) K2) = linearValue graph (Vertex.mk (leader K1) K1) ++ T
derive [committed_prefix] from [genesis_present, no_from_genesis, no_genesis_loop, vertex_round_range,
  genesis_edge_round1, round1_genesis_edge, edge_shape, parents_quorum, leader_rule]
derive [TypeOK] from [genesis_present, no_from_genesis, no_genesis_loop, vertex_round_range,
  genesis_edge_round1, edge_shape]
derive [Agreement] from [log_committed, committed_prefix, edge_shape]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem Agreement_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (dagStore : Type) [dagStore_dec_eq : DecidableEq.{1} dagStore]
    [dagStore_inhabited : Inhabited.{1} dagStore] (vertexSet : Type) [vertexSet_dec_eq : DecidableEq.{1} vertexSet]
    [vertexSet_inhabited : Inhabited.{1} vertexSet] (linearTable : Type)
    [linearTable_dec_eq : DecidableEq.{1} linearTable] [linearTable_inhabited : Inhabited.{1} linearTable]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node (Finset node) dagStore vertexSet linearTable __veil_f)
          (State.Label.toCodomain node (Finset node) dagStore vertexSet linearTable __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node (Finset node) dagStore vertexSet linearTable __veil_f)
          (State.Label.toCodomain node (Finset node) dagStore vertexSet linearTable __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory node (Finset node) dagStore vertexSet linearTable) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) ρ_sub th) →
        (@log_committed ρ σ node node_dec_eq node_inhabited (Finset node)
            (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
            (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
            dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
            linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@committed_prefix ρ σ node node_dec_eq node_inhabited (Finset node)
              (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
              (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
              dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
              linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@edge_shape ρ σ node node_dec_eq node_inhabited (Finset node)
                (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@Agreement ρ σ node node_dec_eq node_inhabited (Finset node)
                (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [log_committed, committed_prefix, edge_shape] (assumptions := [QuorumMinusByzantineIsBlocking, BlockingSetsIntersectQuorums])
  intro hb1 hb2 i hi1 hi2
  have hv : ∀ K s, th.isQuorum s = true → (∀ M ∈ s, th.hasEdge st.graph M (K + 1) (th.leader K) K = true) →
      th.hasVertex st.graph (th.leader K) K = true := by
    intro K s hs he
    obtain ⟨n, _, hn⟩ := h_BlockingSetsIntersectQuorums _ s (h_QuorumMinusByzantineIsBlocking s hs) hs
    exact (h_edge_shape _ _ _ _ (he n hn)).2.1
  rcases h_log_committed n1 hb1 with e1 | ⟨K1, hK1, _, ⟨s1, hs1, he1⟩, hl1⟩
  · simp [e1] at hi1
  rcases h_log_committed n2 hb2 with e2 | ⟨K2, hK2, _, ⟨s2, hs2, he2⟩, hl2⟩
  · simp [e2] at hi2
  rw [hl1] at hi1 ⊢
  rw [hl2] at hi2 ⊢
  rcases le_total K1 K2 with h | h
  · obtain ⟨T, hT⟩ := h_committed_prefix s1 K1 K2 hK1 h hs1 he1 (hv K2 s2 hs2 he2)
    rw [hT]
    show _ = (_ ++ T)[i]?
    rw [List.getElem?_append_left hi1]
  · obtain ⟨T, hT⟩ := h_committed_prefix s2 K2 K1 hK2 h hs2 he2 (hv K1 s1 hs1 he1)
    rw [hT]
    show (_ ++ T)[i]? = _
    rw [List.getElem?_append_left hi2]

@[veil]
theorem ByzantineNodeLater_log_committed (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (dagStore : Type) [dagStore_dec_eq : DecidableEq.{1} dagStore]
    [dagStore_inhabited : Inhabited.{1} dagStore] (vertexSet : Type) [vertexSet_dec_eq : DecidableEq.{1} vertexSet]
    [vertexSet_inhabited : Inhabited.{1} vertexSet] (linearTable : Type)
    [linearTable_dec_eq : DecidableEq.{1} linearTable] [linearTable_inhabited : Inhabited.{1} linearTable]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node (Finset node) dagStore vertexSet linearTable __veil_f)
          (State.Label.toCodomain node (Finset node) dagStore vertexSet linearTable __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node (Finset node) dagStore vertexSet linearTable __veil_f)
          (State.Label.toCodomain node (Finset node) dagStore vertexSet linearTable __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory node (Finset node) dagStore vertexSet linearTable) ρ]
    [CorrectNodeAdvance_dec_0 :
      veil_delta%
        @DagConsensusSailfish.CorrectNodeAdvance._veil_dec_type_0 node (Finset node) dagStore vertexSet
          linearTable χ (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ_rep]
    [CorrectNodeAdvance_dec_3 :
      veil_delta%
        @DagConsensusSailfish.CorrectNodeAdvance._veil_dec_type_3 node (Finset node) dagStore vertexSet
          linearTable χ (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ_rep] :
    ∀ (self : node),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ByzantineNodeLater.ext ρ σ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
          χ_rep_lawful σ_sub ρ_sub CorrectNodeAdvance_dec_0 CorrectNodeAdvance_dec_3 self)
        (@Assumptions ρ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) ρ_sub)
        (@Invariants ρ σ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@log_committed ρ σ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_committed, edge_shape, genesis_present, no_from_genesis, no_genesis_loop, vertex_round_range, genesis_edge_round1, round1_genesis_edge, parents_quorum] (assumptions := [AllNodesContainsEveryNode, QuorumMinusByzantineIsBlocking, BlockingSetsIntersectQuorums, dag_advance_genesis, dag_advance_vertex, dag_advance_genesis_edges, dag_advance_edge, dag_advance_from_genesis, vertex_set_ext, vertex_empty, vertex_insert, vertex_remove, vertex_choice, subdag_vertices, previous_round, previous_candidates, remaining_vertices, order_graph, order_value, linear_graph, linear_total, linear_select, linear_read, descendant_domain, descendant_children, descendant_equation, descendant_read])
  intro hself r hr1 hrmax hrne hfresh hd hdq _ N hN
  have hP := parents_exist th st.graph h_QuorumMinusByzantineIsBlocking h_BlockingSetsIntersectQuorums h_parents_quorum
  have hdne : ∃ m, m ∈ d := by
    obtain ⟨m, _, hm⟩ := h_BlockingSetsIntersectQuorums _ d (h_QuorumMinusByzantineIsBlocking d hdq) hdq
    exact ⟨m, hm⟩
  have STAB := lin_stable_advance th st.graph h_genesis_present h_no_from_genesis h_no_genesis_loop h_vertex_round_range
    h_genesis_edge_round1 h_round1_genesis_edge h_edge_shape hP h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty
    h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates
    h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read
    h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read
    h_dag_advance_genesis h_dag_advance_vertex h_dag_advance_genesis_edges h_dag_advance_edge h_dag_advance_from_genesis
    self r d hfresh (by omega) hrmax hd hdne
  rcases h_log_committed N hN with h | ⟨K, hK1, hK2, ⟨s, hs, hsE⟩, hlog⟩
  · exact Or.inl h
  · right
    obtain ⟨M, hM1, hM2⟩ := h_BlockingSetsIntersectQuorums _ s (h_QuorumMinusByzantineIsBlocking s hs) hs
    have hv := (h_edge_shape _ _ _ _ (hsE M hM2)).2.1
    refine ⟨K, hK1, hK2, ⟨s, hs, fun M hM => (h_dag_advance_edge _ _ _ _ _ _ _ _).2 (Or.inl (hsE M hM))⟩, ?_⟩
    rw [hlog, STAB _ _ hv]

@[veil]
theorem ByzantineNodeFirst_log_committed (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (dagStore : Type) [dagStore_dec_eq : DecidableEq.{1} dagStore]
    [dagStore_inhabited : Inhabited.{1} dagStore] (vertexSet : Type) [vertexSet_dec_eq : DecidableEq.{1} vertexSet]
    [vertexSet_inhabited : Inhabited.{1} vertexSet] (linearTable : Type)
    [linearTable_dec_eq : DecidableEq.{1} linearTable] [linearTable_inhabited : Inhabited.{1} linearTable]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node (Finset node) dagStore vertexSet linearTable __veil_f)
          (State.Label.toCodomain node (Finset node) dagStore vertexSet linearTable __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node (Finset node) dagStore vertexSet linearTable __veil_f)
          (State.Label.toCodomain node (Finset node) dagStore vertexSet linearTable __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory node (Finset node) dagStore vertexSet linearTable) ρ] :
    ∀ (self : node),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ByzantineNodeFirst.ext ρ σ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
          χ_rep_lawful σ_sub ρ_sub self)
        (@Assumptions ρ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) ρ_sub)
        (@Invariants ρ σ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@log_committed ρ σ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_committed, edge_shape, genesis_present, no_from_genesis, no_genesis_loop, vertex_round_range, genesis_edge_round1, round1_genesis_edge, parents_quorum] (assumptions := [AllNodesContainsEveryNode, QuorumMinusByzantineIsBlocking, BlockingSetsIntersectQuorums, dag_start_genesis, dag_start_vertex, dag_start_edge, dag_start_other_edges, dag_start_from_genesis, vertex_set_ext, vertex_empty, vertex_insert, vertex_remove, vertex_choice, subdag_vertices, previous_round, previous_candidates, remaining_vertices, order_graph, order_value, linear_graph, linear_total, linear_select, linear_read, descendant_domain, descendant_children, descendant_equation, descendant_read])
  intro hself _ hfresh N hN
  have hP := parents_exist th st.graph h_QuorumMinusByzantineIsBlocking h_BlockingSetsIntersectQuorums h_parents_quorum
  have STAB := lin_stable_start th st.graph h_genesis_present h_no_from_genesis h_no_genesis_loop h_vertex_round_range
    h_genesis_edge_round1 h_round1_genesis_edge h_edge_shape hP h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty
    h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates
    h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read
    h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read
    h_dag_start_genesis h_dag_start_vertex h_dag_start_edge h_dag_start_other_edges h_dag_start_from_genesis
    self hfresh
  rcases h_log_committed N hN with h | ⟨K, hK1, hK2, ⟨s, hs, hsE⟩, hlog⟩
  · exact Or.inl h
  · right
    obtain ⟨M, hM1, hM2⟩ := h_BlockingSetsIntersectQuorums _ s (h_QuorumMinusByzantineIsBlocking s hs) hs
    have hv := (h_edge_shape _ _ _ _ (hsE M hM2)).2.1
    refine ⟨K, hK1, hK2, ⟨s, hs, fun M hM => by rw [h_dag_start_other_edges]; exact hsE M hM⟩, ?_⟩
    rw [hlog, STAB _ _ hv]

@[veil]
theorem CorrectNodeStart_log_committed (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (dagStore : Type) [dagStore_dec_eq : DecidableEq.{1} dagStore]
    [dagStore_inhabited : Inhabited.{1} dagStore] (vertexSet : Type) [vertexSet_dec_eq : DecidableEq.{1} vertexSet]
    [vertexSet_inhabited : Inhabited.{1} vertexSet] (linearTable : Type)
    [linearTable_dec_eq : DecidableEq.{1} linearTable] [linearTable_inhabited : Inhabited.{1} linearTable]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node (Finset node) dagStore vertexSet linearTable __veil_f)
          (State.Label.toCodomain node (Finset node) dagStore vertexSet linearTable __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node (Finset node) dagStore vertexSet linearTable __veil_f)
          (State.Label.toCodomain node (Finset node) dagStore vertexSet linearTable __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory node (Finset node) dagStore vertexSet linearTable) ρ] :
    ∀ (self : node),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CorrectNodeStart.ext ρ σ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
          χ_rep_lawful σ_sub ρ_sub self)
        (@Assumptions ρ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) ρ_sub)
        (@Invariants ρ σ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@log_committed ρ σ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_committed, edge_shape, genesis_present, no_from_genesis, no_genesis_loop, vertex_round_range, genesis_edge_round1, round1_genesis_edge, parents_quorum, correct_vertex_le_round] (assumptions := [AllNodesContainsEveryNode, QuorumMinusByzantineIsBlocking, BlockingSetsIntersectQuorums, dag_start_genesis, dag_start_vertex, dag_start_edge, dag_start_other_edges, dag_start_from_genesis, vertex_set_ext, vertex_empty, vertex_insert, vertex_remove, vertex_choice, subdag_vertices, previous_round, previous_candidates, remaining_vertices, order_graph, order_value, linear_graph, linear_total, linear_select, linear_read, descendant_domain, descendant_children, descendant_equation, descendant_read])
  intro hself hr0 N hN
  have hP := parents_exist th st.graph h_QuorumMinusByzantineIsBlocking h_BlockingSetsIntersectQuorums h_parents_quorum
  have hfresh : th.hasVertex st.graph self 1 = false := by
    cases h : th.hasVertex st.graph self 1
    · rfl
    · have := h_correct_vertex_le_round self 1 hself h
      omega
  have STAB := lin_stable_start th st.graph h_genesis_present h_no_from_genesis h_no_genesis_loop h_vertex_round_range
    h_genesis_edge_round1 h_round1_genesis_edge h_edge_shape hP h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty
    h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates
    h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read
    h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read
    h_dag_start_genesis h_dag_start_vertex h_dag_start_edge h_dag_start_other_edges h_dag_start_from_genesis
    self hfresh
  rcases h_log_committed N hN with h | ⟨K, hK1, hK2, ⟨s, hs, hsE⟩, hlog⟩
  · exact Or.inl h
  · right
    by_cases hSN : self = N
    · subst hSN
      omega
    obtain ⟨M, hM1, hM2⟩ := h_BlockingSetsIntersectQuorums _ s (h_QuorumMinusByzantineIsBlocking s hs) hs
    have hv := (h_edge_shape _ _ _ _ (hsE M hM2)).2.1
    refine ⟨K, hK1, by rw [if_neg hSN]; exact hK2, ⟨s, hs, fun M hM => by rw [h_dag_start_other_edges]; exact hsE M hM⟩, ?_⟩
    rw [hlog, STAB _ _ hv]

@[veil]
theorem CorrectNodeAdvance_log_committed (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (dagStore : Type) [dagStore_dec_eq : DecidableEq.{1} dagStore]
    [dagStore_inhabited : Inhabited.{1} dagStore] (vertexSet : Type) [vertexSet_dec_eq : DecidableEq.{1} vertexSet]
    [vertexSet_inhabited : Inhabited.{1} vertexSet] (linearTable : Type)
    [linearTable_dec_eq : DecidableEq.{1} linearTable] [linearTable_inhabited : Inhabited.{1} linearTable]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node (Finset node) dagStore vertexSet linearTable __veil_f)
          (State.Label.toCodomain node (Finset node) dagStore vertexSet linearTable __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node (Finset node) dagStore vertexSet linearTable __veil_f)
          (State.Label.toCodomain node (Finset node) dagStore vertexSet linearTable __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory node (Finset node) dagStore vertexSet linearTable) ρ]
    [CorrectNodeAdvance_dec_0 :
      veil_delta%
        @DagConsensusSailfish.CorrectNodeAdvance._veil_dec_type_0 node (Finset node) dagStore vertexSet
          linearTable χ (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ_rep]
    [CorrectNodeAdvance_dec_1 :
      veil_delta%
        @DagConsensusSailfish.CorrectNodeAdvance._veil_dec_type_1 node (Finset node) dagStore vertexSet
          linearTable (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq)]
    [CorrectNodeAdvance_dec_2 :
      veil_delta%
        @DagConsensusSailfish.CorrectNodeAdvance._veil_dec_type_2 node (Finset node) dagStore vertexSet
          linearTable χ (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ_rep]
    [CorrectNodeAdvance_dec_3 :
      veil_delta%
        @DagConsensusSailfish.CorrectNodeAdvance._veil_dec_type_3 node (Finset node) dagStore vertexSet
          linearTable χ (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ_rep]
    [CorrectNodeAdvance_dec_4 :
      veil_delta%
        @DagConsensusSailfish.CorrectNodeAdvance._veil_dec_type_4 node (Finset node) dagStore vertexSet
          linearTable χ (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ_rep] :
    ∀ (self : node),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CorrectNodeAdvance.ext ρ σ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
          χ_rep_lawful σ_sub ρ_sub CorrectNodeAdvance_dec_0 CorrectNodeAdvance_dec_1 CorrectNodeAdvance_dec_2
          CorrectNodeAdvance_dec_3 CorrectNodeAdvance_dec_4 self)
        (@Assumptions ρ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) ρ_sub)
        (@Invariants ρ σ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@log_committed ρ σ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_committed, edge_shape, genesis_present, no_from_genesis, no_genesis_loop, vertex_round_range, genesis_edge_round1, round1_genesis_edge, parents_quorum, correct_vertex_le_round] (assumptions := [AllNodesContainsEveryNode, QuorumMinusByzantineIsBlocking, BlockingSetsIntersectQuorums, dag_advance_genesis, dag_advance_vertex, dag_advance_genesis_edges, dag_advance_edge, dag_advance_from_genesis, vertex_set_ext, vertex_empty, vertex_insert, vertex_remove, vertex_choice, subdag_vertices, previous_round, previous_candidates, remaining_vertices, order_graph, order_value, linear_graph, linear_total, linear_select, linear_read, descendant_domain, descendant_children, descendant_equation, descendant_read])
  intro hself hr0 r hr1 hrmax hlt hd hdq _ _ _
  have hP := parents_exist th st.graph h_QuorumMinusByzantineIsBlocking h_BlockingSetsIntersectQuorums h_parents_quorum
  have hfresh : th.hasVertex st.graph self r = false := by
    cases h : th.hasVertex st.graph self r
    · rfl
    · have := h_correct_vertex_le_round self r hself h
      omega
  have hr2 : 2 ≤ r := by omega
  have hdne : ∃ m, m ∈ d := by
    obtain ⟨m, _, hm⟩ := h_BlockingSetsIntersectQuorums _ d (h_QuorumMinusByzantineIsBlocking d hdq) hdq
    exact ⟨m, hm⟩
  have STAB := lin_stable_advance th st.graph h_genesis_present h_no_from_genesis h_no_genesis_loop h_vertex_round_range
    h_genesis_edge_round1 h_round1_genesis_edge h_edge_shape hP h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty
    h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates
    h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read
    h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read
    h_dag_advance_genesis h_dag_advance_vertex h_dag_advance_genesis_edges h_dag_advance_edge h_dag_advance_from_genesis
    self r d hfresh hr2 hrmax hd hdne
  have hold : ∀ N ∉ th.byz, st.logOf N = [] ∨ ∃ K, 1 ≤ K ∧ (K + 2 ≤ if self = N then r else st.roundOf N) ∧
      (∃ s, th.isQuorum s = true ∧ ∀ M ∈ s, th.hasEdge (th.advanceDag st.graph self r d) M (K + 1) (th.leader K) K = true) ∧
      st.logOf N = th.linearValue (th.advanceDag st.graph self r d) (Vertex.mk (th.leader K) K) := by
    intro N hN
    rcases h_log_committed N hN with h | ⟨K, hK1, hK2, ⟨s, hs, hsE⟩, hlog⟩
    · exact Or.inl h
    · right
      obtain ⟨M, hM1, hM2⟩ := h_BlockingSetsIntersectQuorums _ s (h_QuorumMinusByzantineIsBlocking s hs) hs
      have hv := (h_edge_shape _ _ _ _ (hsE M hM2)).2.1
      refine ⟨K, hK1, ?_, ⟨s, hs, fun M hM => (h_dag_advance_edge _ _ _ _ _ _ _ _).2 (Or.inl (hsE M hM))⟩, by rw [hlog, STAB _ _ hv]⟩
      split_ifs with hSN
      · subst hSN
        omega
      · exact hK2
  split_ifs with hc
  · obtain ⟨h2r, s, hsd, hsq⟩ := hc
    intro N hN
    by_cases hSN : self = N
    · subst hSN
      right
      obtain ⟨M, hM1, hM2⟩ := h_BlockingSetsIntersectQuorums _ s (h_QuorumMinusByzantineIsBlocking s hsq) hsq
      have hME := ((hsd M).1 hM2).2
      rcases (h_dag_advance_edge _ _ _ _ _ _ _ _).1 hME with hold' | ⟨_, h1, _⟩
      · have hv := (h_edge_shape _ _ _ _ hold').2.1
        refine ⟨r - 2, by omega, by rw [if_pos rfl]; omega, ⟨s, hsq, fun M hM => ?_⟩, ?_⟩
        · have h3 := ((hsd M).1 hM).2
          have e : r - 2 + 1 = r - 1 := by omega
          rw [e]
          exact h3
        · rw [if_pos rfl, STAB _ _ hv]
      · omega
    · have h4 := hold N hN
      simp only [if_neg hSN] at h4 ⊢
      exact h4
  · exact hold

@[veil]
theorem committed_prefix_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (dagStore : Type) [dagStore_dec_eq : DecidableEq.{1} dagStore]
    [dagStore_inhabited : Inhabited.{1} dagStore] (vertexSet : Type) [vertexSet_dec_eq : DecidableEq.{1} vertexSet]
    [vertexSet_inhabited : Inhabited.{1} vertexSet] (linearTable : Type)
    [linearTable_dec_eq : DecidableEq.{1} linearTable] [linearTable_inhabited : Inhabited.{1} linearTable]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node (Finset node) dagStore vertexSet linearTable __veil_f)
          (State.Label.toCodomain node (Finset node) dagStore vertexSet linearTable __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node (Finset node) dagStore vertexSet linearTable __veil_f)
          (State.Label.toCodomain node (Finset node) dagStore vertexSet linearTable __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory node (Finset node) dagStore vertexSet linearTable) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) ρ_sub th) →
        (@genesis_present ρ σ node node_dec_eq node_inhabited (Finset node)
            (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
            (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
            dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
            linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@no_from_genesis ρ σ node node_dec_eq node_inhabited (Finset node)
              (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
              (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
              dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
              linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@no_genesis_loop ρ σ node node_dec_eq node_inhabited (Finset node)
                (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@vertex_round_range ρ σ node node_dec_eq node_inhabited (Finset node)
                  (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                  (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                  dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                  linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ
                  χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@genesis_edge_round1 ρ σ node node_dec_eq node_inhabited (Finset node)
                    (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                    (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                    dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                    linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ
                    χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@round1_genesis_edge ρ σ node node_dec_eq node_inhabited (Finset node)
                      (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                      (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                      dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                      linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ
                      χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@edge_shape ρ σ node node_dec_eq node_inhabited (Finset node)
                        (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                        (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                        dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable
                        linearTable_dec_eq linearTable_inhabited
                        (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep χ_rep_lawful
                        σ_sub ρ_sub th st) →
                      (@parents_quorum ρ σ node node_dec_eq node_inhabited (Finset node)
                          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                          dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable
                          linearTable_dec_eq linearTable_inhabited
                          (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                          χ_rep_lawful σ_sub ρ_sub th st) →
                        (@leader_rule ρ σ node node_dec_eq node_inhabited (Finset node)
                            (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                            (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                            dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                            linearTable linearTable_dec_eq linearTable_inhabited
                            (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                            χ_rep_lawful σ_sub ρ_sub th st) →
                          (@committed_prefix ρ σ node node_dec_eq node_inhabited (Finset node)
                            (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                            (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                            dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                            linearTable linearTable_dec_eq linearTable_inhabited
                            (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                            χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [genesis_present, no_from_genesis, no_genesis_loop, vertex_round_range, genesis_edge_round1, round1_genesis_edge, edge_shape, parents_quorum, leader_rule] (assumptions := [AllNodesContainsEveryNode, QuorumMinusByzantineIsBlocking, BlockingSetsIntersectQuorums, vertex_set_ext, vertex_empty, vertex_insert, vertex_remove, vertex_choice, subdag_vertices, previous_round, previous_candidates, remaining_vertices, order_graph, order_value, linear_graph, linear_total, linear_select, linear_read, descendant_domain, descendant_children, descendant_equation, descendant_read])
  have ap : ∀ (a b : List (Vertex node)), Append.append a b = a ++ b := fun _ _ => rfl
  simp only [ap, List.append_assoc] at h_order_graph h_linear_graph h_linear_total h_linear_select h_linear_read
  let th' : Theory node (Finset node) dagStore vertexSet linearTable := ⟨th.nodeCount, th.nodeIndex, th.allNodes, th.byz, th.maxR, th.isQuorum, th.isBlocking, th.leader, th.gst, th.initialDag, th.hasGenesis, th.hasVertex, th.hasGenesisEdge, th.fromGenesis, th.genesisLoop, th.hasEdge, th.dagWellTyped, th.startDag, th.advanceDag, th.vertexMem, th.emptyVertices, th.insertVertex, th.removeVertex, th.chooseVertex, th.subdagVertices, th.useDescendantEquations, th.descendantDomain, th.childrenOfSet, th.descendants, th.previousRound, th.emptyMaximum, th.previousCandidates, th.remainingVertices, th.orderGraph, th.linearGraph, th.orderValue, th.linearAt, th.chosenLinear, th.linearValue⟩
  have hP := parents_exist th' st.graph h_QuorumMinusByzantineIsBlocking h_BlockingSetsIntersectQuorums h_parents_quorum
  have key := prefix_core th' st.graph h_QuorumMinusByzantineIsBlocking h_BlockingSetsIntersectQuorums h_parents_quorum h_leader_rule h_edge_shape
    (fun n r hv => subdag_self th' st.graph h_genesis_present h_no_from_genesis h_no_genesis_loop h_vertex_round_range h_genesis_edge_round1 h_round1_genesis_edge h_edge_shape hP h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read n r hv)
    (fun n0 r0 hv n r m k hx he => subdag_edge th' st.graph h_genesis_present h_no_from_genesis h_no_genesis_loop h_vertex_round_range h_genesis_edge_round1 h_round1_genesis_edge h_edge_shape hP h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read n0 r0 hv n r m k hx he)
    (fun n r hv => prev_leader_char th' st.graph h_genesis_present h_no_from_genesis h_no_genesis_loop h_vertex_round_range h_genesis_edge_round1 h_round1_genesis_edge h_edge_shape hP h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read n r hv)
    (fun n r hv => by
      rw [List.append_assoc]
      exact lin_eq th' st.graph h_genesis_present h_no_from_genesis h_no_genesis_loop h_vertex_round_range h_genesis_edge_round1 h_round1_genesis_edge h_edge_shape hP h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read n r hv)
  exact fun x => key x K1 K2

@[veil]
theorem CorrectNodeAdvance_Liveness (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (dagStore : Type) [dagStore_dec_eq : DecidableEq.{1} dagStore]
    [dagStore_inhabited : Inhabited.{1} dagStore] (vertexSet : Type) [vertexSet_dec_eq : DecidableEq.{1} vertexSet]
    [vertexSet_inhabited : Inhabited.{1} vertexSet] (linearTable : Type)
    [linearTable_dec_eq : DecidableEq.{1} linearTable] [linearTable_inhabited : Inhabited.{1} linearTable]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node (Finset node) dagStore vertexSet linearTable __veil_f)
          (State.Label.toCodomain node (Finset node) dagStore vertexSet linearTable __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node (Finset node) dagStore vertexSet linearTable __veil_f)
          (State.Label.toCodomain node (Finset node) dagStore vertexSet linearTable __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory node (Finset node) dagStore vertexSet linearTable) ρ]
    [CorrectNodeAdvance_dec_0 :
      veil_delta%
        @DagConsensusSailfish.CorrectNodeAdvance._veil_dec_type_0 node (Finset node) dagStore vertexSet
          linearTable χ (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ_rep]
    [CorrectNodeAdvance_dec_1 :
      veil_delta%
        @DagConsensusSailfish.CorrectNodeAdvance._veil_dec_type_1 node (Finset node) dagStore vertexSet
          linearTable (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq)]
    [CorrectNodeAdvance_dec_2 :
      veil_delta%
        @DagConsensusSailfish.CorrectNodeAdvance._veil_dec_type_2 node (Finset node) dagStore vertexSet
          linearTable χ (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ_rep]
    [CorrectNodeAdvance_dec_3 :
      veil_delta%
        @DagConsensusSailfish.CorrectNodeAdvance._veil_dec_type_3 node (Finset node) dagStore vertexSet
          linearTable χ (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ_rep]
    [CorrectNodeAdvance_dec_4 :
      veil_delta%
        @DagConsensusSailfish.CorrectNodeAdvance._veil_dec_type_4 node (Finset node) dagStore vertexSet
          linearTable χ (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ_rep] :
    ∀ (self : node),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CorrectNodeAdvance.ext ρ σ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
          χ_rep_lawful σ_sub ρ_sub CorrectNodeAdvance_dec_0 CorrectNodeAdvance_dec_1 CorrectNodeAdvance_dec_2
          CorrectNodeAdvance_dec_3 CorrectNodeAdvance_dec_4 self)
        (@Assumptions ρ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) ρ_sub)
        (@Invariants ρ σ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@Liveness ρ σ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [Liveness, log_committed, committed_prefix, edge_shape, correct_vertex_le_round, post_gst_votes, genesis_present, no_from_genesis, no_genesis_loop, vertex_round_range, genesis_edge_round1, round1_genesis_edge, parents_quorum] (assumptions := [AllNodesContainsEveryNode, CorrectNodesFormQuorum, QuorumsAreMonotone, QuorumMinusByzantineIsBlocking, BlockingSetsIntersectQuorums, dag_advance_edge, vertex_set_ext, vertex_empty, vertex_insert, vertex_remove, vertex_choice, subdag_vertices, previous_round, previous_candidates, remaining_vertices, order_graph, order_value, linear_graph, linear_total, linear_select, linear_read, descendant_domain, descendant_children, descendant_equation, descendant_read])
  have ap : ∀ (a b : List (Vertex node)), Append.append a b = a ++ b := fun _ _ => rfl
  try simp only [ap, List.append_assoc] at h_order_graph
  try simp only [ap, List.append_assoc] at h_linear_graph
  try simp only [ap, List.append_assoc] at h_linear_total
  try simp only [ap, List.append_assoc] at h_linear_select
  try simp only [ap, List.append_assoc] at h_linear_read
  let th' : Theory node (Finset node) dagStore vertexSet linearTable := ⟨th.nodeCount, th.nodeIndex, th.allNodes, th.byz, th.maxR, th.isQuorum, th.isBlocking, th.leader, th.gst, th.initialDag, th.hasGenesis, th.hasVertex, th.hasGenesisEdge, th.fromGenesis, th.genesisLoop, th.hasEdge, th.dagWellTyped, th.startDag, th.advanceDag, th.vertexMem, th.emptyVertices, th.insertVertex, th.removeVertex, th.chooseVertex, th.subdagVertices, th.useDescendantEquations, th.descendantDomain, th.childrenOfSet, th.descendants, th.previousRound, th.emptyMaximum, th.previousCandidates, th.remainingVertices, th.orderGraph, th.linearGraph, th.orderValue, th.linearAt, th.chosenLinear, th.linearValue⟩
  have hP := parents_exist th' st.graph h_QuorumMinusByzantineIsBlocking h_BlockingSetsIntersectQuorums h_parents_quorum
  have lin_eq' : ∀ (n : node) (r : ℕ), th.hasVertex st.graph n r = true →
      th.linearValue st.graph (Vertex.mk n r) =
        th.linearValue st.graph (th.chooseVertex (th.previousCandidates st.graph (Vertex.mk n r))) ++
          th.orderValue (th.remainingVertices st.graph (Vertex.mk n r)) ++ [Vertex.mk n r] := by
    intro n r hv
    rw [List.append_assoc]
    exact lin_eq th' st.graph h_genesis_present h_no_from_genesis h_no_genesis_loop h_vertex_round_range h_genesis_edge_round1 h_round1_genesis_edge h_edge_shape hP h_AllNodesContainsEveryNode h_vertex_set_ext h_vertex_empty h_vertex_insert h_vertex_remove h_vertex_choice h_subdag_vertices h_previous_round h_previous_candidates h_remaining_vertices h_order_graph h_order_value h_linear_graph h_linear_total h_linear_select h_linear_read h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read n r hv
  intro hself hr0 r hr1 hrmax hrr hd hdq hgst' hlead1 hlead2
  have hold : ∀ n i m j, th.hasEdge (th.advanceDag st.graph self r d) n i m j = true → i ≠ r →
      th.hasEdge st.graph n i m j = true := by
    intro n i m j h hi
    rcases (h_dag_advance_edge d st.graph self r n i m j).mp h with h | ⟨_, h, _⟩
    · exact h
    · exact absurd h hi
  have hne : ∀ q, th.isQuorum q = true → ∃ n, n ∈ q := by
    intro q hq
    obtain ⟨n, _, hn⟩ := h_BlockingSetsIntersectQuorums _ q (h_QuorumMinusByzantineIsBlocking q hq) hq
    exact ⟨n, hn⟩
  have hB : ∀ r1, th.gst ≤ r1 → ¬ r1 + 2 ≤ st.roundOf self → r1 + 2 ≤ r → r = r1 + 2 := by
    intro r1 hg hn hr
    have h1 := hgst' (by omega) self (h_AllNodesContainsEveryNode self) hself
    have h2 := h_correct_vertex_le_round self (r - 1) hself (hd self h1)
    omega
  split_ifs with hc
  · obtain ⟨hr2, s, hs, hsq⟩ := hc
    obtain ⟨m, hm⟩ := hne s hsq
    have hme := ((hs m).mp hm).2
    have hold' := hold _ _ _ _ hme (by omega)
    have hvx : th.hasVertex st.graph (th.leader (r - 2)) (r - 2) = true := (h_edge_shape _ _ _ _ hold').2.1
    intro r1 h1 h1m hg hl n hn hround
    by_cases hnself : self = n
    · subst hnself
      simp only [if_true] at hround ⊢
      by_cases hcase : r1 + 2 ≤ st.roundOf self
      · obtain ⟨i, hi⟩ := h_Liveness r1 h1 h1m hg hl self hself hcase
        rcases h_log_committed self hself with e | ⟨K, hK1, hK2, hKq, hKlog⟩
        · rw [e] at hi; simp at hi
        · rw [hKlog] at hi
          obtain ⟨x, hxq, hxe⟩ := hKq
          obtain ⟨T, hT⟩ := h_committed_prefix x K (r - 2) hK1 (by omega) hxq hxe hvx
          have hT' : th.linearValue st.graph (Vertex.mk (th.leader (r - 2)) (r - 2)) =
            th.linearValue st.graph (Vertex.mk (th.leader K) K) ++ T := hT
          refine ⟨i, ?_⟩
          rw [hT']
          have hlt := (List.getElem?_eq_some_iff.mp hi).1
          rw [List.getElem?_append_left hlt]
          exact hi
      · have hr := hB r1 hg hcase hround
        have e : r - 2 = r1 := by omega
        rw [e] at hvx ⊢
        rw [lin_eq' _ _ hvx]
        refine ⟨(th.linearValue st.graph (th.chooseVertex (th.previousCandidates st.graph (Vertex.mk (th.leader r1) r1))) ++ th.orderValue (th.remainingVertices st.graph (Vertex.mk (th.leader r1) r1))).length, ?_⟩
        simp
    · simp only [hnself, if_false] at hround ⊢
      exact h_Liveness r1 h1 h1m hg hl n hn hround
  · intro r1 h1 h1m hg hl n hn hround
    by_cases hnself : self = n
    · subst hnself
      simp only [if_true] at hround
      by_cases hcase : r1 + 2 ≤ st.roundOf self
      · exact h_Liveness r1 h1 h1m hg hl self hself hcase
      · exfalso
        have hr := hB r1 hg hcase hround
        have e1 : r - 1 = r1 + 1 := by omega
        have e2 : r - 2 = r1 := by omega
        apply hc
        refine ⟨by omega, d.filter (fun n => th.hasEdge (th.advanceDag st.graph self r d) n (r - 1) (th.leader (r - 2)) (r - 2) = true), fun n => by simp [Finset.mem_filter], ?_⟩
        apply h_QuorumsAreMonotone (th.allNodes \ th.byz) _ _ h_CorrectNodesFormQuorum
        intro x hx
        rw [Finset.mem_sdiff] at hx
        have hxd := hgst' (by omega) x hx.1 hx.2
        rw [Finset.mem_filter]
        refine ⟨hxd, ?_⟩
        have hxv := hd x hxd
        rw [e1] at hxv
        have hpv := h_post_gst_votes r1 x h1 hg hl hx.2 hxv
        rw [e1, e2]
        exact (h_dag_advance_edge d st.graph self r x (r1 + 1) (th.leader r1) r1).mpr (Or.inl hpv)
    · simp only [hnself, if_false] at hround
      exact h_Liveness r1 h1 h1m hg hl n hn hround
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/sailfish-bft-consensus-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end DagConsensusSailfish
