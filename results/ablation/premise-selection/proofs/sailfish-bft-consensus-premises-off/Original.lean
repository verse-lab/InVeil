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

-- The build's draft invariant
/-! Draft invariant for Sailfish (version 0).
`correct N` is written `¬ FinSet.mem N byz`.
`committed K` (a quorum of round-(K+1) vertices point to the leader vertex of round K) is
written inline as `∃ Q, isQuorum Q ∧ ∀ M, FinSet.mem M Q → hasEdge graph M (K + 1) (leader K) K`. -/

/-! ## Graph structure (repr) -/

-- [repr] Genesis is always present; no action removes it.
invariant [genesis_present] hasGenesis graph
-- [repr] No arc leaves Genesis (initially none; startDag/advanceDag keep both).
invariant [no_genesis_loop] ¬ genesisLoop graph
invariant [no_from_genesis] ∀ N R, ¬ fromGenesis graph N R
-- [repr] Vertices live in rounds 1..maxR.
invariant [vertex_round_pos] ∀ N R, hasVertex graph N R → 1 ≤ R
invariant [vertex_round_le_max] ∀ N R, hasVertex graph N R → R ≤ maxR
-- [repr] Exactly the round-1 vertices point to Genesis.
invariant [genesis_edge_iff] ∀ N R, hasGenesisEdge graph N R ↔ (hasVertex graph N R ∧ R = 1)
-- [repr] Edges go one round down, between present vertices.
invariant [edge_round] ∀ N R M K, hasEdge graph N R M K → K + 1 = R
invariant [edge_src] ∀ N R M K, hasEdge graph N R M K → hasVertex graph N R
invariant [edge_dst] ∀ N R M K, hasEdge graph N R M K → hasVertex graph M K
-- [arg] A vertex of round ≥ 2 points to a quorum of round R-1 vertices (its delivered set).
invariant [children_quorum] ∀ N R, hasVertex graph N R → 2 ≤ R →
  ∃ Q, isQuorum Q ∧ ∀ M, FinSet.mem M Q → hasEdge graph N R M (R - 1)
-- [repr] Hence it has a child (quorums are nonempty).
invariant [children_nonempty] ∀ N R, hasVertex graph N R → 2 ≤ R →
  ∃ M, hasEdge graph N R M (R - 1)
derive [children_nonempty] from [children_quorum]

derive [TypeOK] from [genesis_present, no_genesis_loop, no_from_genesis, vertex_round_pos,
  genesis_edge_iff, edge_round, edge_src, edge_dst]

/-! ## Correct nodes (repr) -/

-- [repr] A correct node's vertices are at rounds it has reached (so its next vertex is fresh).
invariant [correct_vertex_le_round] ∀ N R, ¬ FinSet.mem N byz → hasVertex graph N R → R ≤ roundOf N
invariant [correct_round_le_max] ∀ N, ¬ FinSet.mem N byz → roundOf N ≤ maxR

/-! ## After GST (arg) -/

-- [arg] From GST on, a correct vertex points to every correct node's previous-round vertex.
invariant [gst_edges_to_correct] ∀ N R M, ¬ FinSet.mem N byz → gst ≤ R → 2 ≤ R →
  hasVertex graph N R → ¬ FinSet.mem M byz → hasEdge graph N R M (R - 1)
-- [arg] From GST on, a correct node advances one round at a time (its own vertex is delivered),
-- so it has a vertex at every round from GST to its current round.
invariant [gst_rounds_filled] ∀ N R, ¬ FinSet.mem N byz → gst ≤ R → 1 ≤ R → R ≤ roundOf N →
  hasVertex graph N R

/-! ## Leader chain (arg) -/

-- [arg] A leader vertex of round R ≥ 2 points to the previous leader vertex, or a quorum of
-- round-R vertices (other than its own) do not (the no-vote certificate it was created with).
invariant [leader_vertex_justified] ∀ R, 2 ≤ R → hasVertex graph (leader R) R →
  hasEdge graph (leader R) R (leader (R - 1)) (R - 1) ∨
  ∃ Q, isQuorum Q ∧ ∀ M, FinSet.mem M Q →
    (M = leader R ∨ (hasVertex graph M R ∧ ¬ hasEdge graph M R (leader (R - 1)) (R - 1)))
-- [arg] A committed leader vertex is pointed to by the next leader vertex (quorum intersection).
invariant [committed_leader_next] ∀ K, 1 ≤ K →
  (∃ Q, isQuorum Q ∧ ∀ M, FinSet.mem M Q → hasEdge graph M (K + 1) (leader K) K) →
  hasVertex graph (leader (K + 1)) (K + 1) →
  hasEdge graph (leader (K + 1)) (K + 1) (leader K) K
-- [arg] Every round-(K+2) vertex reaches a committed leader vertex of round K in two steps.
invariant [committed_reach2] ∀ K,
  (∃ Q, isQuorum Q ∧ ∀ M, FinSet.mem M Q → hasEdge graph M (K + 1) (leader K) K) →
  ∀ N, hasVertex graph N (K + 2) →
    ∃ M, hasEdge graph N (K + 2) M (K + 1) ∧ hasEdge graph M (K + 1) (leader K) K
derive [committed_leader_next] from [leader_vertex_justified]
derive [committed_reach2] from [children_quorum]

/-! ## Logs (arg) -/

-- [arg] A correct node's nonempty log is the linearization of a committed leader vertex.
invariant [log_committed] ∀ N, ¬ FinSet.mem N byz → logOf N ≠ [] →
  ∃ K, 1 ≤ K ∧ hasVertex graph (leader K) K ∧
    (∃ Q, isQuorum Q ∧ ∀ M, FinSet.mem M Q → hasEdge graph M (K + 1) (leader K) K) ∧
    logOf N = linearValue graph (Vertex.mk (leader K) K)
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- lemma module SfBase
section
/-! Shared definitions for the Sailfish linearization library (a clause module only because
model modules may not contain `def`s; nothing here names a clause).
Everything is stated over the model's theory `th`; ghost relations appear unfolded exactly as
`unveil_named` shows them in the goals.

Bundles (`SfWF th g`, `SfAx th`, `SfOps th`) are right-nested conjunctions. Build them in a goal
with the anonymous constructor from the `h_<clause>` / `h_<assumption>` hypotheses, in the order
of the accessor theorems below (`SfWF.genesis`, …), and read them with the accessors.
The `if v = Vertex.genesis` in the Linearize laws uses `Classical.propDecidable`; if a goal's
hypothesis carries another instance, bridge with `__veil_neutralize_decidable_inst at *` or
`convert`. -/

open Classical

/-- Round of a vertex (Genesis: 0). -/
def sfRnd {node : Type} : Vertex node → Nat
  | Vertex.genesis => 0
  | Vertex.mk _ r => r

theorem sfRnd_mk {node : Type} (n : node) (r : Nat) : sfRnd (Vertex.mk n r) = r := rfl
theorem sfRnd_genesis {node : Type} : sfRnd (Vertex.genesis : Vertex node) = 0 := rfl

/-- `dagVertex g v`, unfolded. -/
def sfDagV {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) (g : dagStore)
    (v : Vertex node) : Prop :=
  (v = Vertex.genesis ∧ th.hasGenesis g = true) ∨
    ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true

/-- `dagArc g p q`, unfolded. -/
def sfDagA {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) (g : dagStore)
    (p q : Vertex node) : Prop :=
  (p = Vertex.genesis ∧
      (q = Vertex.genesis ∧ th.genesisLoop g = true ∨
        ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true)) ∨
    ∃ n r, p = Vertex.mk n r ∧
      (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
        ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)

/-- `dagChildEdge g p q` = `dagVertex g q ∧ dagArc g p q`. -/
def sfChild {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) (g : dagStore)
    (p q : Vertex node) : Prop :=
  sfDagV th g q ∧ sfDagA th g p q

/-- `isLeaderVertex v`, unfolded. -/
def sfLeaderV {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) (v : Vertex node) : Prop :=
  v = Vertex.genesis ∨ ∃ r, 0 < r ∧ v = Vertex.mk (th.leader r) r

/-- `hasRound v r`, unfolded. -/
def sfHasRnd {node : Type} (v : Vertex node) (r : Nat) : Prop :=
  (v = Vertex.genesis ∧ r = 0) ∨ ∃ n, v = Vertex.mk n r

/-- `prevLeader g v`. -/
def sfPrev {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) (g : dagStore)
    (v : Vertex node) : Vertex node :=
  th.chooseVertex (th.previousCandidates g v)

/-- Subdag membership is reachability along `sfChild` (to be proved in both modes of
`useDescendantEquations` for well-formed graphs; downstream lemmas take it as a hypothesis). -/
def SfSubdagReach {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) (g : dagStore) : Prop :=
  ∀ v x, sfDagV th g v →
    (th.vertexMem x (th.subdagVertices g v) = true ↔ Relation.ReflTransGen (sfChild th g) v x)

abbrev SfWF_genesis {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) (g : dagStore) : Prop :=
    th.hasGenesis g = true

abbrev SfWF_noLoop {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) (g : dagStore) : Prop :=
    th.genesisLoop g = false

abbrev SfWF_noFrom {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) (g : dagStore) : Prop :=
    ∀ (n : node) (r : ℕ), th.fromGenesis g n r = false

abbrev SfWF_roundPos {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) (g : dagStore) : Prop :=
    ∀ (n : node) (r : ℕ), th.hasVertex g n r = true → 1 ≤ r

abbrev SfWF_roundLe {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) (g : dagStore) : Prop :=
    ∀ (n : node) (r : ℕ), th.hasVertex g n r = true → r ≤ th.maxR

abbrev SfWF_genEdge {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) (g : dagStore) : Prop :=
    ∀ (n : node) (r : ℕ), th.hasGenesisEdge g n r = true ↔ th.hasVertex g n r = true ∧ r = 1

abbrev SfWF_edgeRound {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) (g : dagStore) : Prop :=
    ∀ (n : node) (r : ℕ) (m : node) (k : ℕ), th.hasEdge g n r m k = true → k + 1 = r

abbrev SfWF_edgeSrc {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) (g : dagStore) : Prop :=
    ∀ (n : node) (r : ℕ) (m : node) (k : ℕ), th.hasEdge g n r m k = true → th.hasVertex g n r = true

abbrev SfWF_edgeDst {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) (g : dagStore) : Prop :=
    ∀ (n : node) (r : ℕ) (m : node) (k : ℕ), th.hasEdge g n r m k = true → th.hasVertex g m k = true

abbrev SfWF_child {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) (g : dagStore) : Prop :=
    ∀ (n : node) (r : ℕ), th.hasVertex g n r = true → 2 ≤ r → ∃ m, th.hasEdge g n r m (r - 1) = true

/-- A well-formed graph: the invariant's structural clauses, in the goals' form. Conjuncts, in order: genesis, noLoop, noFrom, roundPos, roundLe, genEdge, edgeRound, edgeSrc, edgeDst, child. -/
def SfWF {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) (g : dagStore) : Prop :=
  SfWF_genesis th g ∧
  SfWF_noLoop th g ∧
  SfWF_noFrom th g ∧
  SfWF_roundPos th g ∧
  SfWF_roundLe th g ∧
  SfWF_genEdge th g ∧
  SfWF_edgeRound th g ∧
  SfWF_edgeSrc th g ∧
  SfWF_edgeDst th g ∧
  SfWF_child th g

theorem SfWF.genesis {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore} (h : SfWF th g) : SfWF_genesis th g := h.1

theorem SfWF.noLoop {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore} (h : SfWF th g) : SfWF_noLoop th g := h.2.1

theorem SfWF.noFrom {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore} (h : SfWF th g) : SfWF_noFrom th g := h.2.2.1

theorem SfWF.roundPos {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore} (h : SfWF th g) : SfWF_roundPos th g := h.2.2.2.1

theorem SfWF.roundLe {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore} (h : SfWF th g) : SfWF_roundLe th g := h.2.2.2.2.1

theorem SfWF.genEdge {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore} (h : SfWF th g) : SfWF_genEdge th g := h.2.2.2.2.2.1

theorem SfWF.edgeRound {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore} (h : SfWF th g) : SfWF_edgeRound th g := h.2.2.2.2.2.2.1

theorem SfWF.edgeSrc {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore} (h : SfWF th g) : SfWF_edgeSrc th g := h.2.2.2.2.2.2.2.1

theorem SfWF.edgeDst {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore} (h : SfWF th g) : SfWF_edgeDst th g := h.2.2.2.2.2.2.2.2.1

theorem SfWF.child {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore} (h : SfWF th g) : SfWF_child th g := h.2.2.2.2.2.2.2.2.2

abbrev SfAx_vertex_set_ext {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (s t : vertexSet), (∀ (x : Vertex node), th.vertexMem x s = th.vertexMem x t) → s = t

abbrev SfAx_vertex_empty {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (x : Vertex node), th.vertexMem x th.emptyVertices = false

abbrev SfAx_vertex_insert {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (s : vertexSet) (x y : Vertex node),
    th.vertexMem x (th.insertVertex s y) = true ↔ th.vertexMem x s = true ∨ x = y

abbrev SfAx_vertex_remove {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (s : vertexSet) (x y : Vertex node),
    th.vertexMem x (th.removeVertex s y) = true ↔ th.vertexMem x s = true ∧ ¬x = y

abbrev SfAx_vertex_choice {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (s : vertexSet) (x : Vertex node),
    th.vertexMem x s = true → th.vertexMem (th.chooseVertex s) s = true

abbrev SfAx_subdag_vertices {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (g : dagStore) (v x : Vertex node),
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
              th.vertexMem x s = true)

abbrev SfAx_descendant_domain {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (g : dagStore) (v x : Vertex node),
    th.useDescendantEquations g = true →
      (th.vertexMem x (th.descendantDomain g v) = true ↔
        (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∨ x = v)

abbrev SfAx_descendant_children {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (g : dagStore) (s : vertexSet) (x : Vertex node),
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
                      ∃ m k, x = Vertex.mk m k ∧ th.hasEdge g n r m k = true)))

abbrev SfAx_descendant_equation {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (g : dagStore) (v : Vertex node) (s : vertexSet) (x : Vertex node),
    th.useDescendantEquations g = true →
      (∀ (p : Vertex node), th.vertexMem p s = true → th.vertexMem p (th.descendantDomain g v) = true) →
        (th.vertexMem x (th.descendants g (th.descendantDomain g v) s) = true ↔
          (∃ p, th.vertexMem p s = true) ∧
            (th.vertexMem x (th.childrenOfSet g s) = true ∨
              th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.childrenOfSet g s)) = true))

abbrev SfAx_descendant_read {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (g : dagStore) (v x : Vertex node),
    th.useDescendantEquations g = true →
      (th.vertexMem x (th.subdagVertices g v) = true ↔
        x = v ∨ th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.insertVertex th.emptyVertices v)) = true)

abbrev SfAx_previous_round {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (g : dagStore) (v : Vertex node),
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
        th.previousRound g v = th.emptyMaximum)

abbrev SfAx_previous_candidates {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (g : dagStore) (v x : Vertex node),
    th.vertexMem x (th.previousCandidates g v) = true ↔
      th.vertexMem x (th.subdagVertices g v) = true ∧
        (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
          (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨ ∃ n, x = Vertex.mk n (th.previousRound g v))

abbrev SfAx_remaining_vertices {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (g : dagStore) (v x : Vertex node),
    th.vertexMem x (th.remainingVertices g v) = true ↔
      th.vertexMem x (th.subdagVertices g v) = true ∧
        th.vertexMem x (th.subdagVertices g (th.chooseVertex (th.previousCandidates g v))) = false ∧ ¬x = v

abbrev SfAx_order_graph {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (s : vertexSet) (q : List (Vertex node)),
    th.orderGraph s q = true ↔
      (∀ (x : Vertex node), th.vertexMem x s = false) ∧ q = [] ∨
        (∃ x, th.vertexMem x s = true) ∧
          ∃ earlierLog,
            th.orderGraph (th.removeVertex s (th.chooseVertex s)) earlierLog = true ∧
              q = earlierLog ++ [th.chooseVertex s]

abbrev SfAx_order_value {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (s : vertexSet) (x : List (Vertex node)),
    th.orderGraph s x = true → th.orderGraph s (th.orderValue s) = true

abbrev SfAx_linear_graph {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (g : dagStore) (v : Vertex node) (q : List (Vertex node)),
    th.linearGraph g v q = true ↔
      (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
        (v = Vertex.genesis ∧ q = [] ∨
          ¬v = Vertex.genesis ∧
            ∃ earlierLog,
              th.linearGraph g (th.chooseVertex (th.previousCandidates g v)) earlierLog = true ∧
                ∃ x, th.orderGraph (th.remainingVertices g v) x = true ∧ q = earlierLog ++ (x ++ [v]))

abbrev SfAx_linear_total {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (g : dagStore),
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
                  (th.orderValue (th.remainingVertices g v) ++ [v])

abbrev SfAx_linear_select {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (g : dagStore) (x : linearTable),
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
                (th.orderValue (th.remainingVertices g v) ++ [v])

abbrev SfAx_linear_read {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (g : dagStore) (v : Vertex node) (x : linearTable),
    (∀ (v : Vertex node),
        (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
          th.linearAt g x v =
            if v = Vertex.genesis then []
            else
              th.linearAt g x (th.chooseVertex (th.previousCandidates g v)) ++
                (th.orderValue (th.remainingVertices g v) ++ [v])) →
      th.linearValue g v = th.linearAt g (th.chosenLinear g) v

abbrev SfAx_NodeIndexBounded {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (n : node), th.nodeIndex n < th.nodeCount

abbrev SfAx_NodeIndexInjective {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (n m : node), th.nodeIndex n = th.nodeIndex m → n = m

/-- The model assumptions about vertex sets, subdags, prior leaders, OrderSet, Linearize and node finiteness, exactly as `unveil_named (assumptions := [...])` states them. Conjuncts, in order: vertex_set_ext, vertex_empty, vertex_insert, vertex_remove, vertex_choice, subdag_vertices, descendant_domain, descendant_children, descendant_equation, descendant_read, previous_round, previous_candidates, remaining_vertices, order_graph, order_value, linear_graph, linear_total, linear_select, linear_read, NodeIndexBounded, NodeIndexInjective. -/
def SfAx {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
  SfAx_vertex_set_ext th ∧
  SfAx_vertex_empty th ∧
  SfAx_vertex_insert th ∧
  SfAx_vertex_remove th ∧
  SfAx_vertex_choice th ∧
  SfAx_subdag_vertices th ∧
  SfAx_descendant_domain th ∧
  SfAx_descendant_children th ∧
  SfAx_descendant_equation th ∧
  SfAx_descendant_read th ∧
  SfAx_previous_round th ∧
  SfAx_previous_candidates th ∧
  SfAx_remaining_vertices th ∧
  SfAx_order_graph th ∧
  SfAx_order_value th ∧
  SfAx_linear_graph th ∧
  SfAx_linear_total th ∧
  SfAx_linear_select th ∧
  SfAx_linear_read th ∧
  SfAx_NodeIndexBounded th ∧
  SfAx_NodeIndexInjective th

theorem SfAx.vertex_set_ext {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfAx th) : SfAx_vertex_set_ext th := h.1

theorem SfAx.vertex_empty {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfAx th) : SfAx_vertex_empty th := h.2.1

theorem SfAx.vertex_insert {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfAx th) : SfAx_vertex_insert th := h.2.2.1

theorem SfAx.vertex_remove {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfAx th) : SfAx_vertex_remove th := h.2.2.2.1

theorem SfAx.vertex_choice {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfAx th) : SfAx_vertex_choice th := h.2.2.2.2.1

theorem SfAx.subdag_vertices {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfAx th) : SfAx_subdag_vertices th := h.2.2.2.2.2.1

theorem SfAx.descendant_domain {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfAx th) : SfAx_descendant_domain th := h.2.2.2.2.2.2.1

theorem SfAx.descendant_children {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfAx th) : SfAx_descendant_children th := h.2.2.2.2.2.2.2.1

theorem SfAx.descendant_equation {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfAx th) : SfAx_descendant_equation th := h.2.2.2.2.2.2.2.2.1

theorem SfAx.descendant_read {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfAx th) : SfAx_descendant_read th := h.2.2.2.2.2.2.2.2.2.1

theorem SfAx.previous_round {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfAx th) : SfAx_previous_round th := h.2.2.2.2.2.2.2.2.2.2.1

theorem SfAx.previous_candidates {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfAx th) : SfAx_previous_candidates th := h.2.2.2.2.2.2.2.2.2.2.2.1

theorem SfAx.remaining_vertices {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfAx th) : SfAx_remaining_vertices th := h.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem SfAx.order_graph {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfAx th) : SfAx_order_graph th := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem SfAx.order_value {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfAx th) : SfAx_order_value th := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem SfAx.linear_graph {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfAx th) : SfAx_linear_graph th := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem SfAx.linear_total {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfAx th) : SfAx_linear_total th := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem SfAx.linear_select {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfAx th) : SfAx_linear_select th := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem SfAx.linear_read {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfAx th) : SfAx_linear_read th := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem SfAx.NodeIndexBounded {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfAx th) : SfAx_NodeIndexBounded th := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem SfAx.NodeIndexInjective {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfAx th) : SfAx_NodeIndexInjective th := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

abbrev SfOps_dag_start_genesis {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (g : dagStore) (self : node), th.hasGenesis (th.startDag g self) = th.hasGenesis g

abbrev SfOps_dag_start_vertex {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (g : dagStore) (self n : node) (r : ℕ),
    th.hasVertex (th.startDag g self) n r = true ↔ th.hasVertex g n r = true ∨ n = self ∧ r = 1

abbrev SfOps_dag_start_edge {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (g : dagStore) (self n : node) (r : ℕ),
    th.hasGenesisEdge (th.startDag g self) n r = true ↔ th.hasGenesisEdge g n r = true ∨ n = self ∧ r = 1

abbrev SfOps_dag_start_other_edges {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (g : dagStore) (self n : node) (r : ℕ) (m : node) (k : ℕ),
    th.hasEdge (th.startDag g self) n r m k = th.hasEdge g n r m k

abbrev SfOps_dag_start_from_genesis {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (g : dagStore) (self : node),
    (∀ (n : node) (r : ℕ), th.fromGenesis (th.startDag g self) n r = th.fromGenesis g n r) ∧
      th.genesisLoop (th.startDag g self) = th.genesisLoop g

abbrev SfOps_dag_advance_genesis {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ),
    th.hasGenesis (th.advanceDag g self r d) = th.hasGenesis g

abbrev SfOps_dag_advance_vertex {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ) (n : node) (k : ℕ),
    th.hasVertex (th.advanceDag g self r d) n k = true ↔ th.hasVertex g n k = true ∨ n = self ∧ k = r

abbrev SfOps_dag_advance_genesis_edges {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ) (n : node) (k : ℕ),
    th.hasGenesisEdge (th.advanceDag g self r d) n k = th.hasGenesisEdge g n k

abbrev SfOps_dag_advance_edge {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ) (n : node) (i : ℕ) (m : node) (j : ℕ),
    th.hasEdge (th.advanceDag g self r d) n i m j = true ↔
      th.hasEdge g n i m j = true ∨ n = self ∧ i = r ∧ j = r - 1 ∧ m ∈ d

abbrev SfOps_dag_advance_from_genesis {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
    ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ),
    (∀ (n : node) (k : ℕ), th.fromGenesis (th.advanceDag g self r d) n k = th.fromGenesis g n k) ∧
      th.genesisLoop (th.advanceDag g self r d) = th.genesisLoop g

/-- The `startDag` / `advanceDag` laws, as the goals state them. Conjuncts, in order: dag_start_genesis, dag_start_vertex, dag_start_edge, dag_start_other_edges, dag_start_from_genesis, dag_advance_genesis, dag_advance_vertex, dag_advance_genesis_edges, dag_advance_edge, dag_advance_from_genesis. -/
def SfOps {node dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) : Prop :=
  SfOps_dag_start_genesis th ∧
  SfOps_dag_start_vertex th ∧
  SfOps_dag_start_edge th ∧
  SfOps_dag_start_other_edges th ∧
  SfOps_dag_start_from_genesis th ∧
  SfOps_dag_advance_genesis th ∧
  SfOps_dag_advance_vertex th ∧
  SfOps_dag_advance_genesis_edges th ∧
  SfOps_dag_advance_edge th ∧
  SfOps_dag_advance_from_genesis th

theorem SfOps.dag_start_genesis {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfOps th) : SfOps_dag_start_genesis th := h.1

theorem SfOps.dag_start_vertex {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfOps th) : SfOps_dag_start_vertex th := h.2.1

theorem SfOps.dag_start_edge {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfOps th) : SfOps_dag_start_edge th := h.2.2.1

theorem SfOps.dag_start_other_edges {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfOps th) : SfOps_dag_start_other_edges th := h.2.2.2.1

theorem SfOps.dag_start_from_genesis {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfOps th) : SfOps_dag_start_from_genesis th := h.2.2.2.2.1

theorem SfOps.dag_advance_genesis {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfOps th) : SfOps_dag_advance_genesis th := h.2.2.2.2.2.1

theorem SfOps.dag_advance_vertex {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfOps th) : SfOps_dag_advance_vertex th := h.2.2.2.2.2.2.1

theorem SfOps.dag_advance_genesis_edges {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfOps th) : SfOps_dag_advance_genesis_edges th := h.2.2.2.2.2.2.2.1

theorem SfOps.dag_advance_edge {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfOps th) : SfOps_dag_advance_edge th := h.2.2.2.2.2.2.2.2.1

theorem SfOps.dag_advance_from_genesis {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} (h : SfOps th) : SfOps_dag_advance_from_genesis th := h.2.2.2.2.2.2.2.2.2
end

-- lemma module SfLinA
section
open Classical

theorem sf_reach_genesis {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (wf : SfWF th g) (v : Vertex node) (hv : sfDagV th g v) :
    Relation.ReflTransGen (sfChild th g) v Vertex.genesis := by
  have key : ∀ r : Nat, ∀ v : Vertex node, sfDagV th g v → sfRnd v = r →
      Relation.ReflTransGen (sfChild th g) v Vertex.genesis := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro v hv hr
      rcases hv with ⟨rfl, _⟩ | ⟨n, k, rfl, hvx⟩
      · exact Relation.ReflTransGen.refl
      · simp only [sfRnd] at hr
        subst hr
        have h1 := wf.roundPos n k hvx
        by_cases hk : k = 1
        · subst hk
          have he : th.hasGenesisEdge g n 1 = true := (wf.genEdge n 1).2 ⟨hvx, rfl⟩
          apply Relation.ReflTransGen.single
          refine ⟨Or.inl ⟨rfl, wf.genesis⟩, Or.inr ⟨n, 1, rfl, Or.inl ⟨rfl, he⟩⟩⟩
        · obtain ⟨m, hm⟩ := wf.child n k hvx (by omega)
          have hd := wf.edgeDst n k m (k - 1) hm
          have hr := wf.edgeRound n k m (k - 1) hm
          have hch : sfChild th g (Vertex.mk n k) (Vertex.mk m (k - 1)) :=
            ⟨Or.inr ⟨m, k - 1, rfl, hd⟩, Or.inr ⟨n, k, rfl, Or.inr ⟨m, k - 1, rfl, hm⟩⟩⟩
          have := ih (k - 1) (by omega) (Vertex.mk m (k - 1)) (Or.inr ⟨m, k - 1, rfl, hd⟩) rfl
          exact Relation.ReflTransGen.head hch this
  exact key _ v hv rfl

theorem sf_order_exists {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable}
    (ax : SfAx th) (l : List (Vertex node)) (s : vertexSet)
    (hs : ∀ x, th.vertexMem x s = true → x ∈ l) : ∃ q, th.orderGraph s q = true := by
  have key : ∀ n : Nat, ∀ (l : List (Vertex node)) (s : vertexSet), l.length = n →
      (∀ x, th.vertexMem x s = true → x ∈ l) → ∃ q, th.orderGraph s q = true := by
    intro n
    induction n with
    | zero =>
      intro l s hl hs
      have hl' : l = [] := List.length_eq_zero_iff.mp hl
      subst hl'
      refine ⟨[], (ax.order_graph s []).2 (Or.inl ⟨?_, rfl⟩)⟩
      intro x
      cases h : th.vertexMem x s
      · rfl
      · exact absurd (hs x h) (by simp)
    | succ n ih =>
      intro l s hl hs
      by_cases hall : ∀ x, th.vertexMem x s = false
      · exact ⟨[], (ax.order_graph s []).2 (Or.inl ⟨hall, rfl⟩)⟩
      · push_neg at hall
        obtain ⟨x0, hx0⟩ := hall
        have hx0' : th.vertexMem x0 s = true := by simpa using hx0
        have hc : th.vertexMem (th.chooseVertex s) s = true := ax.vertex_choice s x0 hx0'
        have hcl : th.chooseVertex s ∈ l := hs _ hc
        have hlen : (l.erase (th.chooseVertex s)).length = n := by
          rw [List.length_erase_of_mem hcl]; omega
        obtain ⟨q', hq'⟩ := ih (l.erase (th.chooseVertex s)) (th.removeVertex s (th.chooseVertex s)) hlen (by
          intro x hx
          have := (ax.vertex_remove s x (th.chooseVertex s)).1 hx
          exact List.mem_erase_of_ne this.2 |>.2 (hs x this.1))
        refine ⟨q' ++ [th.chooseVertex s], (ax.order_graph s _).2 (Or.inr ⟨⟨x0, hx0'⟩, q', hq', rfl⟩)⟩
  exact key _ l s rfl hs
end

-- lemma module SfLinB
section
open Classical

theorem sf_prev_facts {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (ax : SfAx th) (wf : SfWF th g) (hR : SfSubdagReach th g)
    (v : Vertex node) (hv : sfDagV th g v) (hne : v ≠ Vertex.genesis) :
    sfDagV th g (sfPrev th g v) ∧ sfLeaderV th (sfPrev th g v) ∧
      sfRnd (sfPrev th g v) = th.previousRound g v ∧ th.previousRound g v < sfRnd v ∧
      Relation.ReflTransGen (sfChild th g) v (sfPrev th g v) ∧
      (∀ x, Relation.ReflTransGen (sfChild th g) v x → sfLeaderV th x → sfRnd x < sfRnd v →
        sfRnd x ≤ th.previousRound g v) := by
  have hrnd : ∀ x : Vertex node, (x = Vertex.genesis ∧ sfRnd x = 0 ∨ ∃ m, x = Vertex.mk m (sfRnd x)) := by
    intro x; cases x <;> simp [sfRnd]
  obtain ⟨n, r, rfl, hvx⟩ : ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true := by
    rcases hv with ⟨h, _⟩ | h
    · exact absurd h hne
    · exact h
  have hr1 : 1 ≤ r := wf.roundPos n r hvx
  have hgenR := sf_reach_genesis wf (Vertex.mk n r) hv
  have hgenSub : th.vertexMem Vertex.genesis (th.subdagVertices g (Vertex.mk n r)) = true :=
    (hR (Vertex.mk n r) Vertex.genesis hv).2 hgenR
  let P : ℕ → Prop := fun k => k < r ∧ ∃ x, th.vertexMem x (th.subdagVertices g (Vertex.mk n r)) = true ∧
    (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
    (x = Vertex.genesis ∧ k = 0 ∨ ∃ n, x = Vertex.mk n k)
  have hP0 : P 0 := ⟨by omega, Vertex.genesis, hgenSub, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hPK : P (Nat.findGreatest P r) := Nat.findGreatest_spec (P := P) (m := 0) (Nat.zero_le _) hP0
  have hmax : ∀ k, P k → k ≤ Nat.findGreatest P r := fun k hk => Nat.le_findGreatest (by have := hk.1; omega) hk
  obtain ⟨hKr, x2, hx2m, hx2l, hx2r⟩ := hPK
  have hax := (ax.previous_round g (Vertex.mk n r)).1 (Nat.findGreatest P r) r (Or.inr ⟨n, rfl⟩) hKr x2 hx2m hx2l hx2r
    (by
      intro k x3 hx3 hk x4 hx4m hx4l hx4r
      have : x3 = r := by
        rcases hx3 with ⟨h, _⟩ | ⟨m, h⟩
        · cases h
        · cases h; rfl
      subst this
      exact hmax k ⟨hk, x4, hx4m, hx4l, hx4r⟩)
  obtain ⟨⟨bound, hb, hlt, x, hxm, hxl, hxr⟩, hgreat⟩ := hax
  have hbr : bound = r := by
    rcases hb with ⟨h, _⟩ | ⟨m, h⟩
    · cases h
    · cases h; rfl
  subst hbr
  have hcand : th.vertexMem x (th.previousCandidates g (Vertex.mk n bound)) = true :=
    (ax.previous_candidates g _ x).2 ⟨hxm, hxl, hxr⟩
  have hch := ax.vertex_choice _ x hcand
  obtain ⟨hpsub, hpl, hpr⟩ := (ax.previous_candidates g _ _).1 hch
  have hprnd : sfRnd (sfPrev th g (Vertex.mk n bound)) = th.previousRound g (Vertex.mk n bound) := by
    show sfRnd (th.chooseVertex _) = _
    rcases hpr with ⟨h, h2⟩ | ⟨m, h⟩
    · rw [h, h2]; rfl
    · rw [h]; rfl
  have hreach : Relation.ReflTransGen (sfChild th g) (Vertex.mk n bound) (sfPrev th g (Vertex.mk n bound)) :=
    (hR _ _ hv).1 hpsub
  have hlt' : th.previousRound g (Vertex.mk n bound) < sfRnd (Vertex.mk n bound) := hlt
  refine ⟨?_, hpl, hprnd, hlt', hreach, ?_⟩
  · rcases hreach.cases_tail with h | ⟨c, _, hc⟩
    · exfalso
      have := congrArg sfRnd h
      rw [hprnd] at this
      simp only [sfRnd] at this
      omega
    · exact hc.1
  · intro y hy hyl hyr
    have hysub := (hR _ _ hv).2 hy
    exact hgreat (sfRnd y) bound (Or.inr ⟨n, rfl⟩) hyr y hysub hyl (hrnd y)
end

-- lemma module SfLin
section
open Classical

theorem sf_lin_exists {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (ax : SfAx th) (wf : SfWF th g) (hR : SfSubdagReach th g)
    (hfin : ∃ l : List (Vertex node), ∀ x, sfDagV th g x → x ∈ l) :
    ∀ v, sfDagV th g v → ∃ q, th.linearGraph g v q = true := by
  obtain ⟨l, hl⟩ := hfin
  have key : ∀ r : Nat, ∀ v : Vertex node, sfDagV th g v → sfRnd v = r →
      ∃ q, th.linearGraph g v q = true := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro v hv hr
      by_cases hne : v = Vertex.genesis
      · subst hne
        exact ⟨[], (ax.linear_graph g _ []).2 ⟨hv, Or.inl ⟨rfl, rfl⟩⟩⟩
      · obtain ⟨hpd, _, hprnd, hplt, _, _⟩ := sf_prev_facts ax wf hR v hv hne
        obtain ⟨e, he⟩ := ih (sfRnd (sfPrev th g v)) (by omega) (sfPrev th g v) hpd rfl
        obtain ⟨x, hx⟩ := sf_order_exists ax (v :: l) (th.remainingVertices g v) (by
          intro y hy
          have hy' := (ax.remaining_vertices g v y).1 hy
          have hreach := (hR v y hv).1 hy'.1
          rcases hreach.cases_tail with h | ⟨c, _, hc⟩
          · subst h; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hl y hc.1))
        exact ⟨e ++ (x ++ [v]), (ax.linear_graph g v _).2 ⟨hv, Or.inr ⟨hne, e, he, x, hx, rfl⟩⟩⟩
  exact fun v hv => key _ v hv rfl

theorem sf_lin_rec {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (ax : SfAx th) (wf : SfWF th g) (hR : SfSubdagReach th g)
    (hfin : ∃ l : List (Vertex node), ∀ x, sfDagV th g x → x ∈ l) :
    th.linearValue g Vertex.genesis = [] ∧
      ∀ v, sfDagV th g v → v ≠ Vertex.genesis →
        th.linearValue g v = th.linearValue g (sfPrev th g v) ++ (th.orderValue (th.remainingVertices g v) ++ [v]) := by
  have hlin := sf_lin_exists ax wf hR hfin
  obtain ⟨f, hf⟩ := ax.linear_total g hlin
  have hsel := ax.linear_select g f hf
  have hgd : sfDagV th g Vertex.genesis := Or.inl ⟨rfl, wf.genesis⟩
  refine ⟨?_, ?_⟩
  · rw [ax.linear_read g _ f hf, hsel _ hgd, if_pos rfl]
  · intro v hv hne
    have hpd := (sf_prev_facts ax wf hR v hv hne).1
    rw [ax.linear_read g v f hf, ax.linear_read g (sfPrev th g v) f hf, hsel v hv, if_neg hne]
    rfl

theorem sf_lin_mem_self {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (ax : SfAx th) (wf : SfWF th g) (hR : SfSubdagReach th g)
    (hfin : ∃ l : List (Vertex node), ∀ x, sfDagV th g x → x ∈ l)
    (n : node) (r : ℕ) (h : th.hasVertex g n r = true) :
    ∃ i : ℕ, (th.linearValue g (Vertex.mk n r))[i]? = some (Vertex.mk n r) := by
  have hv : sfDagV th g (Vertex.mk n r) := Or.inr ⟨n, r, rfl, h⟩
  have hne : (Vertex.mk n r : Vertex node) ≠ Vertex.genesis := by intro h; cases h
  have hrec := (sf_lin_rec ax wf hR hfin).2 _ hv hne
  have hmem : (Vertex.mk n r : Vertex node) ∈ th.linearValue g (Vertex.mk n r) := by
    rw [hrec]; simp
  exact List.mem_iff_getElem?.mp hmem
end

-- lemma module SfReachBasic
section
open Classical

theorem sfChild_rnd_lt {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (wf : SfWF th g) {p q : Vertex node} (h : sfChild th g p q) : sfRnd q < sfRnd p := by
  obtain ⟨_, hA⟩ := h
  rcases hA with ⟨rfl, ⟨rfl, hl⟩ | ⟨m, k, rfl, hf⟩⟩ | ⟨n, r, rfl, ⟨rfl, he⟩ | ⟨m, k, rfl, he⟩⟩
  · have h0 : th.genesisLoop g = false := wf.noLoop
    rw [h0] at hl; exact absurd hl (by decide)
  · have h0 : th.fromGenesis g m k = false := wf.noFrom m k
    rw [h0] at hf; exact absurd hf (by decide)
  · have h1 : th.hasVertex g n r = true ∧ r = 1 := (wf.genEdge n r).1 he
    rw [sfRnd_genesis, sfRnd_mk]; omega
  · have h1 : k + 1 = r := wf.edgeRound n r m k he
    rw [sfRnd_mk, sfRnd_mk]; omega

theorem sfChild_src {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (wf : SfWF th g) {p q : Vertex node} (h : sfChild th g p q) :
    ∃ n r, p = Vertex.mk n r ∧ th.hasVertex g n r = true := by
  obtain ⟨_, hA⟩ := h
  rcases hA with ⟨rfl, ⟨rfl, hl⟩ | ⟨m, k, rfl, hf⟩⟩ | ⟨n, r, rfl, ⟨rfl, he⟩ | ⟨m, k, rfl, he⟩⟩
  · have h0 : th.genesisLoop g = false := wf.noLoop
    rw [h0] at hl; exact absurd hl (by decide)
  · have h0 : th.fromGenesis g m k = false := wf.noFrom m k
    rw [h0] at hf; exact absurd hf (by decide)
  · exact ⟨n, r, rfl, ((wf.genEdge n r).1 he).1⟩
  · exact ⟨n, r, rfl, wf.edgeSrc n r m k he⟩

theorem sf_vset_of_list {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable}
    (ax : SfAx th) (l : List (Vertex node)) :
    ∃ s : vertexSet, ∀ x, th.vertexMem x s = true ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨th.emptyVertices, fun x => by simp [ax.vertex_empty x]⟩
  | cons a l ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨th.insertVertex s a, fun x => by
      rw [ax.vertex_insert s x a, hs x, List.mem_cons]; exact Or.comm⟩

theorem sf_nodes_list {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable}
    (ax : SfAx th) : ∃ L : List node, ∀ n, n ∈ L := by
  refine ⟨(List.range th.nodeCount).filterMap (fun k =>
    if h : ∃ n, th.nodeIndex n = k then some (Classical.choose h) else none), ?_⟩
  intro n
  rw [List.mem_filterMap]
  refine ⟨th.nodeIndex n, List.mem_range.mpr (ax.NodeIndexBounded n), ?_⟩
  have h : ∃ m, th.nodeIndex m = th.nodeIndex n := ⟨n, rfl⟩
  rw [dif_pos h]
  exact congrArg some (ax.NodeIndexInjective _ _ (Classical.choose_spec h))

theorem sf_dag_finite {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (ax : SfAx th) (wf : SfWF th g) :
    ∃ l : List (Vertex node), ∀ x, sfDagV th g x → x ∈ l := by
  obtain ⟨L, hL⟩ := sf_nodes_list ax
  refine ⟨Vertex.genesis :: L.flatMap (fun n => (List.range (th.maxR + 1)).map (Vertex.mk n)), ?_⟩
  intro x hx
  rcases hx with ⟨rfl, _⟩ | ⟨n, r, rfl, hr⟩
  · exact List.mem_cons.mpr (Or.inl rfl)
  · apply List.mem_cons.mpr
    right
    rw [List.mem_flatMap]
    refine ⟨n, hL n, ?_⟩
    rw [List.mem_map]
    exact ⟨r, List.mem_range.mpr (Nat.lt_succ_of_le (wf.roundLe n r hr)), rfl⟩

theorem sf_rtg_dag {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    {v x : Vertex node} (hv : sfDagV th g v)
    (h : Relation.ReflTransGen (sfChild th g) v x) : sfDagV th g x := by
  induction h with
  | refl => exact hv
  | tail _ hc _ => exact hc.1
end

-- lemma module SfDagOps
section
theorem SfDagOps_dagA_congr {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g g' : dagStore}
    (hloop : th.genesisLoop g' = th.genesisLoop g)
    (hfrom : ∀ n r, th.fromGenesis g' n r = th.fromGenesis g n r)
    (v w : Vertex node)
    (hge : ∀ n r, v = Vertex.mk n r → (th.hasGenesisEdge g' n r = true ↔ th.hasGenesisEdge g n r = true))
    (he : ∀ n r m k, v = Vertex.mk n r → (th.hasEdge g' n r m k = true ↔ th.hasEdge g n r m k = true)) :
    sfDagA th g' v w ↔ sfDagA th g v w := by
  unfold sfDagA
  constructor
  · rintro (⟨hv, hq⟩ | ⟨n, r, hv, hq⟩)
    · left
      refine ⟨hv, ?_⟩
      rcases hq with ⟨h, h'⟩ | ⟨m, k, h, h'⟩
      · left; exact ⟨h, by rw [← hloop]; exact h'⟩
      · right; exact ⟨m, k, h, by rw [← hfrom]; exact h'⟩
    · right
      refine ⟨n, r, hv, ?_⟩
      rcases hq with ⟨h, h'⟩ | ⟨m, k, h, h'⟩
      · left; exact ⟨h, (hge n r hv).1 h'⟩
      · right; exact ⟨m, k, h, (he n r m k hv).1 h'⟩
  · rintro (⟨hv, hq⟩ | ⟨n, r, hv, hq⟩)
    · left
      refine ⟨hv, ?_⟩
      rcases hq with ⟨h, h'⟩ | ⟨m, k, h, h'⟩
      · left; exact ⟨h, by rw [hloop]; exact h'⟩
      · right; exact ⟨m, k, h, by rw [hfrom]; exact h'⟩
    · right
      refine ⟨n, r, hv, ?_⟩
      rcases hq with ⟨h, h'⟩ | ⟨m, k, h, h'⟩
      · left; exact ⟨h, (hge n r hv).2 h'⟩
      · right; exact ⟨m, k, h, (he n r m k hv).2 h'⟩

theorem SfDagOps_arc_dst {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (wf : SfWF th g) (p q : Vertex node) (h : sfDagA th g p q) : sfDagV th g q := by
  rcases h with ⟨hp, hq⟩ | ⟨n, r, hp, hq⟩
  · rcases hq with ⟨_, h'⟩ | ⟨m, k, _, h'⟩
    · have := wf.noLoop
      rw [this] at h'
      exact absurd h' (by simp)
    · have := wf.noFrom m k
      rw [this] at h'
      exact absurd h' (by simp)
  · rcases hq with ⟨h, _⟩ | ⟨m, k, h, h'⟩
    · exact Or.inl ⟨h, wf.genesis⟩
    · exact Or.inr ⟨m, k, h, wf.edgeDst n r m k h'⟩

theorem SfDagOps_child_iff {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (wf : SfWF th g) (p q : Vertex node) : sfChild th g p q ↔ sfDagA th g p q :=
  ⟨fun h => h.2, fun h => ⟨SfDagOps_arc_dst wf p q h, h⟩⟩

theorem SfDagOps_ext_of {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g g' : dagStore}
    (wf : SfWF th g)
    (hmono : ∀ v, sfDagV th g v → sfDagV th g' v)
    (hloop : th.genesisLoop g' = th.genesisLoop g)
    (hfrom : ∀ n r, th.fromGenesis g' n r = th.fromGenesis g n r)
    (hge : ∀ v, sfDagV th g v → ∀ n r, v = Vertex.mk n r → (th.hasGenesisEdge g' n r = true ↔ th.hasGenesisEdge g n r = true))
    (he : ∀ v, sfDagV th g v → ∀ n r m k, v = Vertex.mk n r → (th.hasEdge g' n r m k = true ↔ th.hasEdge g n r m k = true)) :
    (∀ v, sfDagV th g v → sfDagV th g' v) ∧
      (∀ v w, sfDagV th g v → (sfChild th g' v w ↔ sfChild th g v w)) := by
  refine ⟨hmono, ?_⟩
  intro v w hv
  have hc := SfDagOps_dagA_congr hloop hfrom v w (hge v hv) (he v hv)
  constructor
  · intro h
    exact ⟨SfDagOps_arc_dst wf v w (hc.1 h.2), hc.1 h.2⟩
  · intro h
    exact ⟨hmono w h.1, hc.2 h.2⟩

theorem SfDagOps_vtx_old {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (v : Vertex node) (hv : sfDagV th g v) (n : node) (r : ℕ) (h : v = Vertex.mk n r) :
    th.hasVertex g n r = true := by
  rcases hv with ⟨h1, _⟩ | ⟨n', r', h1, h2⟩
  · rw [h1] at h; cases h
  · rw [h1] at h
    cases h
    exact h2

theorem sf_wf_advance {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (ops : SfOps th) (wf : SfWF th g) (self : node) (r : ℕ) (d : Finset node)
    (hfresh : th.hasVertex g self r = false) (hd : ∀ n ∈ d, th.hasVertex g n (r - 1) = true)
    (hne : ∃ n, n ∈ d) (h2 : 2 ≤ r) (hr : r ≤ th.maxR) :
    SfWF th (th.advanceDag g self r d) := by
  have hv := ops.dag_advance_vertex d g self r
  have he := ops.dag_advance_edge d g self r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (ops.dag_advance_genesis d g self r).trans wf.genesis
  · exact (ops.dag_advance_from_genesis d g self r).2.trans wf.noLoop
  · exact fun n k => ((ops.dag_advance_from_genesis d g self r).1 n k).trans (wf.noFrom n k)
  · intro n k h
    rcases (hv n k).1 h with h | ⟨_, hk⟩
    · exact wf.roundPos n k h
    · omega
  · intro n k h
    rcases (hv n k).1 h with h | ⟨_, hk⟩
    · exact wf.roundLe n k h
    · omega
  · intro n k
    rw [ops.dag_advance_genesis_edges d g self r n k]
    constructor
    · intro h
      have := (wf.genEdge n k).1 h
      exact ⟨(hv n k).2 (Or.inl this.1), this.2⟩
    · rintro ⟨h1, h2'⟩
      rcases (hv n k).1 h1 with h | ⟨_, hk⟩
      · exact (wf.genEdge n k).2 ⟨h, h2'⟩
      · omega
  · intro n i m j h
    rcases (he n i m j).1 h with h | ⟨_, hi, hj, _⟩
    · exact wf.edgeRound n i m j h
    · omega
  · intro n i m j h
    rcases (he n i m j).1 h with h | ⟨hn, hi, _, _⟩
    · exact (hv n i).2 (Or.inl (wf.edgeSrc n i m j h))
    · exact (hv n i).2 (Or.inr ⟨hn, hi⟩)
  · intro n i m j h
    rcases (he n i m j).1 h with h | ⟨_, _, hj, hm⟩
    · exact (hv m j).2 (Or.inl (wf.edgeDst n i m j h))
    · exact (hv m j).2 (Or.inl (by rw [hj]; exact hd m hm))
  · intro n i h hi
    rcases (hv n i).1 h with h | ⟨hn, hk⟩
    · obtain ⟨m, hm⟩ := wf.child n i h hi
      exact ⟨m, (he n i m (i - 1)).2 (Or.inl hm)⟩
    · obtain ⟨m, hm⟩ := hne
      exact ⟨m, (he n i m (i - 1)).2 (Or.inr ⟨hn, hk, by rw [hk], hm⟩)⟩

theorem sf_ext_advance {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (ops : SfOps th) (wf : SfWF th g) (self : node) (r : ℕ) (d : Finset node)
    (hfresh : th.hasVertex g self r = false) :
    (∀ v, sfDagV th g v → sfDagV th (th.advanceDag g self r d) v) ∧
      (∀ v w, sfDagV th g v →
        (sfChild th (th.advanceDag g self r d) v w ↔ sfChild th g v w)) := by
  apply SfDagOps_ext_of wf
  · intro v hv
    rcases hv with ⟨h1, h2⟩ | ⟨n, k, h1, h2⟩
    · exact Or.inl ⟨h1, by rw [ops.dag_advance_genesis d g self r]; exact h2⟩
    · exact Or.inr ⟨n, k, h1, (ops.dag_advance_vertex d g self r n k).2 (Or.inl h2)⟩
  · exact (ops.dag_advance_from_genesis d g self r).2
  · exact (ops.dag_advance_from_genesis d g self r).1
  · intro v hv n k hvk
    rw [ops.dag_advance_genesis_edges d g self r n k]
  · intro v hv n i m j hvk
    rw [ops.dag_advance_edge d g self r n i m j]
    have hold := SfDagOps_vtx_old v hv n i hvk
    constructor
    · rintro (h | ⟨hn, hi, _, _⟩)
      · exact h
      · subst hn; subst hi; rw [hfresh] at hold; exact absurd hold (by simp)
    · intro h; exact Or.inl h

theorem sf_wf_start {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (ops : SfOps th) (wf : SfWF th g) (self : node)
    (hfresh : th.hasVertex g self 1 = false) (hmax : 1 ≤ th.maxR) :
    SfWF th (th.startDag g self) := by
  have hv := ops.dag_start_vertex g self
  have hge := ops.dag_start_edge g self
  have he := ops.dag_start_other_edges g self
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (ops.dag_start_genesis g self).trans wf.genesis
  · exact (ops.dag_start_from_genesis g self).2.trans wf.noLoop
  · exact fun n k => ((ops.dag_start_from_genesis g self).1 n k).trans (wf.noFrom n k)
  · intro n k h
    rcases (hv n k).1 h with h | ⟨_, hk⟩
    · exact wf.roundPos n k h
    · omega
  · intro n k h
    rcases (hv n k).1 h with h | ⟨_, hk⟩
    · exact wf.roundLe n k h
    · omega
  · intro n k
    constructor
    · intro h
      rcases (hge n k).1 h with h | ⟨hn, hk⟩
      · have := (wf.genEdge n k).1 h
        exact ⟨(hv n k).2 (Or.inl this.1), this.2⟩
      · exact ⟨(hv n k).2 (Or.inr ⟨hn, hk⟩), hk⟩
    · rintro ⟨h1, h2'⟩
      rcases (hv n k).1 h1 with h | ⟨hn, hk⟩
      · exact (hge n k).2 (Or.inl ((wf.genEdge n k).2 ⟨h, h2'⟩))
      · exact (hge n k).2 (Or.inr ⟨hn, hk⟩)
  · intro n i m j h
    rw [he n i m j] at h
    exact wf.edgeRound n i m j h
  · intro n i m j h
    rw [he n i m j] at h
    exact (hv n i).2 (Or.inl (wf.edgeSrc n i m j h))
  · intro n i m j h
    rw [he n i m j] at h
    exact (hv m j).2 (Or.inl (wf.edgeDst n i m j h))
  · intro n i h hi
    rcases (hv n i).1 h with h | ⟨_, hk⟩
    · obtain ⟨m, hm⟩ := wf.child n i h hi
      exact ⟨m, by rw [he]; exact hm⟩
    · omega

theorem sf_ext_start {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (ops : SfOps th) (wf : SfWF th g) (self : node)
    (hfresh : th.hasVertex g self 1 = false) :
    (∀ v, sfDagV th g v → sfDagV th (th.startDag g self) v) ∧
      (∀ v w, sfDagV th g v →
        (sfChild th (th.startDag g self) v w ↔ sfChild th g v w)) := by
  apply SfDagOps_ext_of wf
  · intro v hv
    rcases hv with ⟨h1, h2⟩ | ⟨n, k, h1, h2⟩
    · exact Or.inl ⟨h1, by rw [ops.dag_start_genesis g self]; exact h2⟩
    · exact Or.inr ⟨n, k, h1, (ops.dag_start_vertex g self n k).2 (Or.inl h2)⟩
  · exact (ops.dag_start_from_genesis g self).2
  · exact (ops.dag_start_from_genesis g self).1
  · intro v hv n i hvk
    have hold := SfDagOps_vtx_old v hv n i hvk
    rw [ops.dag_start_edge g self n i]
    constructor
    · rintro (h | ⟨hn, hi⟩)
      · exact h
      · subst hn; subst hi; rw [hfresh] at hold; exact absurd hold (by simp)
    · intro h; exact Or.inl h
  · intro v hv n i m j hvk
    rw [ops.dag_start_other_edges g self n i m j]

theorem SfDagOps_step_edge {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (wf : SfWF th g) (n : node) (r : ℕ) (m : node) (k : ℕ)
    (h : th.hasEdge g n r m k = true) :
    sfChild th g (Vertex.mk n r) (Vertex.mk m k) :=
  ⟨Or.inr ⟨m, k, rfl, wf.edgeDst n r m k h⟩, Or.inr ⟨n, r, rfl, Or.inr ⟨m, k, rfl, h⟩⟩⟩

theorem sf_reach_committed {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (wf : SfWF th g) (a : ℕ) (ha : 1 ≤ a)
    (hnext : th.hasVertex g (th.leader (a + 1)) (a + 1) = true →
      th.hasEdge g (th.leader (a + 1)) (a + 1) (th.leader a) a = true)
    (h2 : ∀ n, th.hasVertex g n (a + 2) = true →
      ∃ m, th.hasEdge g n (a + 2) m (a + 1) = true ∧
        th.hasEdge g m (a + 1) (th.leader a) a = true)
    (c : ℕ) (hac : a < c) (hc : th.hasVertex g (th.leader c) c = true) :
    Relation.ReflTransGen (sfChild th g) (Vertex.mk (th.leader c) c) (Vertex.mk (th.leader a) a) := by
  have key : ∀ j n, a + 2 ≤ j → th.hasVertex g n j = true →
      Relation.ReflTransGen (sfChild th g) (Vertex.mk n j) (Vertex.mk (th.leader a) a) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro n hj hv
      rcases Nat.eq_or_lt_of_le hj with hj' | hj'
      · subst hj'
        obtain ⟨m, h1, h2'⟩ := h2 n hv
        exact Relation.ReflTransGen.head (SfDagOps_step_edge wf _ _ _ _ h1)
          (Relation.ReflTransGen.single (SfDagOps_step_edge wf _ _ _ _ h2'))
      · obtain ⟨m, hm⟩ := wf.child n j hv (by omega)
        have hmv := wf.edgeDst n j m (j - 1) hm
        have := ih (j - 1) (by omega) m (by omega) hmv
        exact Relation.ReflTransGen.head (SfDagOps_step_edge wf _ _ _ _ hm) this
  have hcase : c = a + 1 ∨ a + 2 ≤ c := by omega
  rcases hcase with hc1 | hc2
  · subst hc1
    exact Relation.ReflTransGen.single (SfDagOps_step_edge wf _ _ _ _ (hnext hc))
  · exact key c _ hc2 hc
end

-- lemma module SfReach
section
open Classical

theorem sf_subdag_reach_false {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (ax : SfAx th) (wf : SfWF th g) (hm : th.useDescendantEquations g = false)
    (v x : Vertex node) :
    th.vertexMem x (th.subdagVertices g v) = true ↔ Relation.ReflTransGen (sfChild th g) v x := by
  rw [ax.subdag_vertices g v x hm]
  constructor
  · intro H
    obtain ⟨L, hL⟩ := sf_dag_finite ax wf
    have hin : ∀ y, Relation.ReflTransGen (sfChild th g) v y → y ∈ v :: L := by
      intro y h
      induction h with
      | refl => exact List.mem_cons.mpr (Or.inl rfl)
      | tail _ hc _ => exact List.mem_cons.mpr (Or.inr (hL _ hc.1))
    obtain ⟨s, hs⟩ := sf_vset_of_list ax
      ((v :: L).filter (fun y => decide (Relation.ReflTransGen (sfChild th g) v y)))
    have key : ∀ y, th.vertexMem y s = true ↔ Relation.ReflTransGen (sfChild th g) v y := by
      intro y
      rw [hs y, List.mem_filter, decide_eq_true_iff]
      exact ⟨fun h => h.2, fun h => ⟨hin y h, h⟩⟩
    exact (key x).1 (H s ((key v).2 Relation.ReflTransGen.refl)
      (fun p q hp hq hpq => (key q).2 (((key p).1 hp).tail ⟨hq, hpq⟩)))
  · intro h s hvs hcl
    induction h with
    | refl => exact hvs
    | tail _ hc ih => exact hcl _ _ ih hc.1 hc.2

theorem sf_desc_char {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (ax : SfAx th) (wf : SfWF th g) (hm : th.useDescendantEquations g = true)
    (v : Vertex node) :
    ∀ (B : Nat) (s : vertexSet),
      (∀ p, th.vertexMem p s = true →
        th.vertexMem p (th.descendantDomain g v) = true ∧ sfRnd p < B) →
      ∀ x, (th.vertexMem x (th.descendants g (th.descendantDomain g v) s) = true ↔
        ∃ p, th.vertexMem p s = true ∧ Relation.TransGen (sfChild th g) p x) := by
  intro B
  induction B with
  | zero =>
    intro s hs x
    rw [ax.descendant_equation g v s x hm (fun p hp => (hs p hp).1)]
    constructor
    · rintro ⟨⟨p, hp⟩, _⟩; exact absurd (hs p hp).2 (Nat.not_lt_zero _)
    · rintro ⟨p, hp, _⟩; exact absurd (hs p hp).2 (Nat.not_lt_zero _)
  | succ B ih =>
    intro s hs x
    have hch : ∀ c, th.vertexMem c (th.childrenOfSet g s) = true ↔
        ∃ p, th.vertexMem p s = true ∧ sfChild th g p c :=
      fun c => ax.descendant_children g s c hm
    have hs' : ∀ c, th.vertexMem c (th.childrenOfSet g s) = true →
        th.vertexMem c (th.descendantDomain g v) = true ∧ sfRnd c < B := by
      intro c hc
      obtain ⟨p, hp, hpc⟩ := (hch c).1 hc
      refine ⟨(ax.descendant_domain g v c hm).2 (Or.inl hpc.1), ?_⟩
      have h1 := sfChild_rnd_lt wf hpc
      have h2 := (hs p hp).2
      omega
    rw [ax.descendant_equation g v s x hm (fun p hp => (hs p hp).1), ih _ hs' x, hch x]
    constructor
    · rintro ⟨_, ⟨p, hp, hpx⟩ | ⟨c, hc, hcx⟩⟩
      · exact ⟨p, hp, Relation.TransGen.single hpx⟩
      · obtain ⟨p, hp, hpc⟩ := (hch c).1 hc
        exact ⟨p, hp, Relation.TransGen.head hpc hcx⟩
    · rintro ⟨p, hp, hpx⟩
      refine ⟨⟨p, hp⟩, ?_⟩
      obtain ⟨c, hpc, hcx⟩ := Relation.TransGen.head'_iff.mp hpx
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hcx with rfl | hcx
      · exact Or.inl ⟨p, hp, hpc⟩
      · exact Or.inr ⟨c, (hch c).2 ⟨p, hp, hpc⟩, hcx⟩

theorem sf_subdag_reach_true {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (ax : SfAx th) (wf : SfWF th g) (hm : th.useDescendantEquations g = true)
    (v x : Vertex node) :
    th.vertexMem x (th.subdagVertices g v) = true ↔ Relation.ReflTransGen (sfChild th g) v x := by
  rw [ax.descendant_read g v x hm]
  have hs0 : ∀ p, th.vertexMem p (th.insertVertex th.emptyVertices v) = true →
      th.vertexMem p (th.descendantDomain g v) = true ∧ sfRnd p < sfRnd v + 1 := by
    intro p hp
    rw [ax.vertex_insert th.emptyVertices p v, ax.vertex_empty p] at hp
    have hpv : p = v := by simpa using hp
    subst hpv
    exact ⟨(ax.descendant_domain g p p hm).2 (Or.inr rfl), Nat.lt_succ_self _⟩
  rw [sf_desc_char ax wf hm v _ _ hs0 x, Relation.reflTransGen_iff_eq_or_transGen]
  constructor
  · rintro (rfl | ⟨p, hp, hpx⟩)
    · exact Or.inl rfl
    · rw [ax.vertex_insert th.emptyVertices p v, ax.vertex_empty p] at hp
      have hpv : p = v := by simpa using hp
      subst hpv
      exact Or.inr hpx
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr ⟨v, (ax.vertex_insert th.emptyVertices v v).2 (Or.inr rfl), h⟩

theorem sf_subdag_reach {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (ax : SfAx th) (wf : SfWF th g) : SfSubdagReach th g := by
  intro v x _
  cases hm : th.useDescendantEquations g
  · exact sf_subdag_reach_false ax wf hm v x
  · exact sf_subdag_reach_true ax wf hm v x

theorem sf_reach_stable {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable}
    (ax : SfAx th) {g g' : dagStore} (wf : SfWF th g) (wf' : SfWF th g')
    (hV : ∀ v, sfDagV th g v → sfDagV th g' v)
    (hC : ∀ v w, sfDagV th g v → (sfChild th g' v w ↔ sfChild th g v w))
    (v : Vertex node) (hv : sfDagV th g v) :
    ∀ x, Relation.ReflTransGen (sfChild th g') v x ↔ Relation.ReflTransGen (sfChild th g) v x := by
  intro x
  constructor
  · intro h
    have : Relation.ReflTransGen (sfChild th g) v x ∧ sfDagV th g x := by
      induction h with
      | refl => exact ⟨Relation.ReflTransGen.refl, hv⟩
      | tail _ hc ih =>
        have hc' := (hC _ _ ih.2).1 hc
        exact ⟨ih.1.tail hc', hc'.1⟩
    exact this.1
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail hb hc ih => exact ih.tail ((hC _ _ (sf_rtg_dag hv hb)).2 hc)

theorem sf_subdag_stable {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable}
    (ax : SfAx th) {g g' : dagStore} (wf : SfWF th g) (wf' : SfWF th g')
    (hV : ∀ v, sfDagV th g v → sfDagV th g' v)
    (hC : ∀ v w, sfDagV th g v → (sfChild th g' v w ↔ sfChild th g v w))
    (v : Vertex node) (hv : sfDagV th g v) :
    th.subdagVertices g' v = th.subdagVertices g v := by
  apply ax.vertex_set_ext
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [sf_subdag_reach ax wf' v x (hV v hv), sf_subdag_reach ax wf v x hv]
  exact sf_reach_stable ax wf wf' hV hC v hv x
end

-- lemma module SfComp
section
open Classical

theorem sf_lin_prefix_R {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (ax : SfAx th) (wf : SfWF th g) (hR : SfSubdagReach th g)
    (hfin : ∃ l : List (Vertex node), ∀ x, sfDagV th g x → x ∈ l)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hLa : th.hasVertex g (th.leader a) a = true) (hLb : th.hasVertex g (th.leader b) b = true)
    (hreach : ∀ c, a < c → th.hasVertex g (th.leader c) c = true →
      Relation.ReflTransGen (sfChild th g) (Vertex.mk (th.leader c) c) (Vertex.mk (th.leader a) a)) :
    th.linearValue g (Vertex.mk (th.leader a) a) <+: th.linearValue g (Vertex.mk (th.leader b) b) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    rcases Nat.eq_or_lt_of_le hab with h | h
    · subst h; exact List.prefix_refl _
    · have hvb : sfDagV th g (Vertex.mk (th.leader b) b) := Or.inr ⟨_, b, rfl, hLb⟩
      have hne : (Vertex.mk (th.leader b) b : Vertex node) ≠ Vertex.genesis := by intro h; cases h
      obtain ⟨hpd, hpl, hprnd, hplt, _, hmax⟩ := sf_prev_facts ax wf hR _ hvb hne
      have hac : a ≤ th.previousRound g (Vertex.mk (th.leader b) b) :=
        hmax _ (hreach b h hLb) (Or.inr ⟨a, ha, rfl⟩) (by simpa [sfRnd] using h)
      have hplt' : th.previousRound g (Vertex.mk (th.leader b) b) < b := by simpa [sfRnd] using hplt
      set c := th.previousRound g (Vertex.mk (th.leader b) b) with hc
      have hp : sfPrev th g (Vertex.mk (th.leader b) b) = Vertex.mk (th.leader c) c := by
        rcases hpl with h0 | ⟨r, hr, hpr⟩
        · rw [h0] at hprnd; simp [sfRnd] at hprnd; omega
        · rw [hpr] at hprnd ⊢; simp [sfRnd] at hprnd; subst hprnd; rfl
      have hLc : th.hasVertex g (th.leader c) c = true := by
        rw [hp] at hpd
        rcases hpd with ⟨h0, _⟩ | ⟨n, r, hq, hh⟩
        · cases h0
        · cases hq; exact hh
      have h1 := ih c hplt' hac hLc
      have h2 := (sf_lin_rec ax wf hR hfin).2 _ hvb hne
      rw [hp] at h2
      exact h1.trans (h2 ▸ List.prefix_append _ _)

theorem sf_lin_stable_R {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable}
    (ax : SfAx th) {g g' : dagStore} (wf : SfWF th g) (wf' : SfWF th g')
    (hR : SfSubdagReach th g) (hR' : SfSubdagReach th g')
    (hfin : ∃ l : List (Vertex node), ∀ x, sfDagV th g x → x ∈ l)
    (hfin' : ∃ l : List (Vertex node), ∀ x, sfDagV th g' x → x ∈ l)
    (hV : ∀ v, sfDagV th g v → sfDagV th g' v)
    (hsub : ∀ v, sfDagV th g v → th.subdagVertices g' v = th.subdagVertices g v)
    (v : Vertex node) (hv : sfDagV th g v) :
    th.linearValue g' v = th.linearValue g v := by
  have key : ∀ r : Nat, ∀ v : Vertex node, sfDagV th g v → sfRnd v = r →
      th.linearValue g' v = th.linearValue g v := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro v hv hr
      by_cases hne : v = Vertex.genesis
      · subst hne
        rw [(sf_lin_rec ax wf hR hfin).1, (sf_lin_rec ax wf' hR' hfin').1]
      · have hv' := hV v hv
        obtain ⟨hpd, hpl, hprnd, hplt, hpreach, hmax⟩ := sf_prev_facts ax wf hR v hv hne
        obtain ⟨hpd', hpl', hprnd', hplt', hpreach', hmax'⟩ := sf_prev_facts ax wf' hR' v hv' hne
        have hreq : ∀ x, Relation.ReflTransGen (sfChild th g') v x ↔
            Relation.ReflTransGen (sfChild th g) v x := by
          intro x
          rw [← hR' v x hv', ← hR v x hv, hsub v hv]
        have hpr : th.previousRound g' v = th.previousRound g v := by
          have h1 := hmax _ ((hreq _).1 hpreach') hpl' (by omega)
          have h2 := hmax' _ ((hreq _).2 hpreach) hpl (by omega)
          omega
        have hpc : th.previousCandidates g' v = th.previousCandidates g v := by
          apply ax.vertex_set_ext
          intro x
          rw [Bool.eq_iff_iff, ax.previous_candidates, ax.previous_candidates, hsub v hv, hpr]
        have hpp : sfPrev th g' v = sfPrev th g v := by
          unfold sfPrev; rw [hpc]
        have hrem : th.remainingVertices g' v = th.remainingVertices g v := by
          apply ax.vertex_set_ext
          intro x
          rw [Bool.eq_iff_iff, ax.remaining_vertices, ax.remaining_vertices, hpc, hsub v hv]
          have := hsub _ hpd
          unfold sfPrev at this
          rw [this]
        rw [(sf_lin_rec ax wf hR hfin).2 v hv hne, (sf_lin_rec ax wf' hR' hfin').2 v hv' hne,
          hpp, hrem, ih (sfRnd (sfPrev th g v)) (by omega) _ hpd rfl]
  exact key _ v hv rfl
end

-- lemma module SfComp2
section
open Classical

theorem sf_lin_prefix {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (ax : SfAx th) (wf : SfWF th g) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hLa : th.hasVertex g (th.leader a) a = true) (hLb : th.hasVertex g (th.leader b) b = true)
    (hnext : th.hasVertex g (th.leader (a + 1)) (a + 1) = true →
      th.hasEdge g (th.leader (a + 1)) (a + 1) (th.leader a) a = true)
    (h2 : ∀ n, th.hasVertex g n (a + 2) = true →
      ∃ m, th.hasEdge g n (a + 2) m (a + 1) = true ∧
        th.hasEdge g m (a + 1) (th.leader a) a = true) :
    th.linearValue g (Vertex.mk (th.leader a) a) <+: th.linearValue g (Vertex.mk (th.leader b) b) :=
  sf_lin_prefix_R ax wf (sf_subdag_reach ax wf) (sf_dag_finite ax wf) a b ha hab hLa hLb
    (fun c hac hc => sf_reach_committed wf a ha hnext h2 c hac hc)

theorem sf_lin_stable_advance {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (ax : SfAx th) (ops : SfOps th) (wf : SfWF th g) (self : node) (r : ℕ) (d : Finset node)
    (hfresh : th.hasVertex g self r = false) (hd : ∀ n ∈ d, th.hasVertex g n (r - 1) = true)
    (hne : ∃ n, n ∈ d) (h2 : 2 ≤ r) (hr : r ≤ th.maxR)
    (v : Vertex node) (hv : sfDagV th g v) :
    th.linearValue (th.advanceDag g self r d) v = th.linearValue g v := by
  have wf' := sf_wf_advance ops wf self r d hfresh hd hne h2 hr
  obtain ⟨hV, hC⟩ := sf_ext_advance ops wf self r d hfresh
  exact sf_lin_stable_R ax wf wf' (sf_subdag_reach ax wf) (sf_subdag_reach ax wf')
    (sf_dag_finite ax wf) (sf_dag_finite ax wf') hV
    (fun w hw => sf_subdag_stable ax wf wf' hV hC w hw) v hv

theorem sf_lin_stable_start {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (ax : SfAx th) (ops : SfOps th) (wf : SfWF th g) (self : node)
    (hfresh : th.hasVertex g self 1 = false) (hmax : 1 ≤ th.maxR)
    (v : Vertex node) (hv : sfDagV th g v) :
    th.linearValue (th.startDag g self) v = th.linearValue g v := by
  have wf' := sf_wf_start ops wf self hfresh hmax
  obtain ⟨hV, hC⟩ := sf_ext_start ops wf self hfresh
  exact sf_lin_stable_R ax wf wf' (sf_subdag_reach ax wf) (sf_subdag_reach ax wf')
    (sf_dag_finite ax wf) (sf_dag_finite ax wf') hV
    (fun w hw => sf_subdag_stable ax wf wf' hV hC w hw) v hv

theorem sf_lin_mem {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (ax : SfAx th) (wf : SfWF th g) (n : node) (r : ℕ) (h : th.hasVertex g n r = true) :
    ∃ i : ℕ, (th.linearValue g (Vertex.mk n r))[i]? = some (Vertex.mk n r) :=
  sf_lin_mem_self ax wf (sf_subdag_reach ax wf) (sf_dag_finite ax wf) n r h
end

-- lemma module SfCompat
section
theorem sf_getElem?_of_prefix {α : Type} {l1 l2 : List α} (h : l1 <+: l2) (i : ℕ)
    (hi : i < l1.length) : l1[i]? = l2[i]? := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left hi]

theorem sf_committed_compat {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (ax : SfAx th) (wf : SfWF th g) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hLa : th.hasVertex g (th.leader a) a = true) (hLb : th.hasVertex g (th.leader b) b = true)
    (hnexta : th.hasVertex g (th.leader (a + 1)) (a + 1) = true →
      th.hasEdge g (th.leader (a + 1)) (a + 1) (th.leader a) a = true)
    (h2a : ∀ n, th.hasVertex g n (a + 2) = true →
      ∃ m, th.hasEdge g n (a + 2) m (a + 1) = true ∧
        th.hasEdge g m (a + 1) (th.leader a) a = true)
    (hnextb : th.hasVertex g (th.leader (b + 1)) (b + 1) = true →
      th.hasEdge g (th.leader (b + 1)) (b + 1) (th.leader b) b = true)
    (h2b : ∀ n, th.hasVertex g n (b + 2) = true →
      ∃ m, th.hasEdge g n (b + 2) m (b + 1) = true ∧
        th.hasEdge g m (b + 1) (th.leader b) b = true)
    (i : ℕ) (hi1 : i < (th.linearValue g (Vertex.mk (th.leader a) a)).length)
    (hi2 : i < (th.linearValue g (Vertex.mk (th.leader b) b)).length) :
    (th.linearValue g (Vertex.mk (th.leader a) a))[i]? =
      (th.linearValue g (Vertex.mk (th.leader b) b))[i]? := by
  rcases le_total a b with hab | hab
  · exact sf_getElem?_of_prefix (sf_lin_prefix ax wf a b ha hab hLa hLb hnexta h2a) i hi1
  · exact (sf_getElem?_of_prefix (sf_lin_prefix ax wf b a hb hab hLb hLa hnextb h2b) i hi2).symm
end

-- lemma module SfLive
section
theorem sf_mem_of_prefix {α : Type} {l1 l2 : List α} (h : l1 <+: l2) {i : ℕ} {x : α}
    (hi : l1[i]? = some x) : l2[i]? = some x := by
  have hlt : i < l1.length := by
    rcases Nat.lt_or_ge i l1.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hi; cases hi
  rw [← sf_getElem?_of_prefix h i hlt]
  exact hi

theorem sf_live_mem {node dagStore vertexSet linearTable : Type}
    {th : Theory node (Finset node) dagStore vertexSet linearTable} {g : dagStore}
    (ax : SfAx th) (wf : SfWF th g) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hLa : th.hasVertex g (th.leader a) a = true) (hLb : th.hasVertex g (th.leader b) b = true)
    (hnext : th.hasVertex g (th.leader (a + 1)) (a + 1) = true →
      th.hasEdge g (th.leader (a + 1)) (a + 1) (th.leader a) a = true)
    (h2 : ∀ n, th.hasVertex g n (a + 2) = true →
      ∃ m, th.hasEdge g n (a + 2) m (a + 1) = true ∧
        th.hasEdge g m (a + 1) (th.leader a) a = true) :
    ∃ i : ℕ, (th.linearValue g (Vertex.mk (th.leader b) b))[i]? = some (Vertex.mk (th.leader a) a) := by
  obtain ⟨i, hi⟩ := sf_lin_mem ax wf _ _ hLa
  exact ⟨i, sf_mem_of_prefix (sf_lin_prefix ax wf a b ha hab hLa hLb hnext h2) hi⟩
end

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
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
  unveil_named [genesis_present, no_genesis_loop, no_from_genesis, vertex_round_pos, vertex_round_le_max, genesis_edge_iff, edge_round, edge_src, edge_dst, children_nonempty, log_committed, correct_vertex_le_round] (assumptions := [vertex_set_ext, vertex_empty, vertex_insert, vertex_remove, vertex_choice, subdag_vertices, descendant_domain, descendant_children, descendant_equation, descendant_read, previous_round, previous_candidates, remaining_vertices, order_graph, order_value, linear_graph, linear_total, linear_select, linear_read, NodeIndexBounded, NodeIndexInjective, dag_start_genesis, dag_start_vertex, dag_start_edge, dag_start_other_edges, dag_start_from_genesis, dag_advance_genesis, dag_advance_vertex, dag_advance_genesis_edges, dag_advance_edge, dag_advance_from_genesis, RoundsStartAtOne])
  have ops : SfOps th := ⟨h_dag_start_genesis, h_dag_start_vertex, h_dag_start_edge, h_dag_start_other_edges, h_dag_start_from_genesis, h_dag_advance_genesis, h_dag_advance_vertex, h_dag_advance_genesis_edges, h_dag_advance_edge, h_dag_advance_from_genesis⟩
  have wf : SfWF th st.graph := ⟨h_genesis_present, h_no_genesis_loop, h_no_from_genesis, h_vertex_round_pos, h_vertex_round_le_max, h_genesis_edge_iff, h_edge_round, h_edge_src, h_edge_dst, h_children_nonempty⟩
  have ax : SfAx th := ⟨h_vertex_set_ext, h_vertex_empty, h_vertex_insert, h_vertex_remove, h_vertex_choice, h_subdag_vertices, h_descendant_domain, h_descendant_children, h_descendant_equation, h_descendant_read, h_previous_round, h_previous_candidates, h_remaining_vertices, h_order_graph, h_order_value, h_linear_graph, by convert h_linear_total, by convert h_linear_select, by convert h_linear_read, h_NodeIndexBounded, h_NodeIndexInjective⟩
  intro hself hr0 N hN hne
  obtain ⟨K, hK, hv, ⟨Q, hQ, hQe⟩, hlog⟩ := h_log_committed N hN hne
  have hfresh : th.hasVertex st.graph self 1 = false := by
    by_contra h
    have := h_correct_vertex_le_round self 1 hself (by simpa using h)
    omega
  refine ⟨K, hK, ?_, ⟨Q, hQ, ?_⟩, ?_⟩
  · rw [h_dag_start_vertex]; exact Or.inl hv
  · intro M hM; rw [h_dag_start_other_edges]; exact hQe M hM
  · rw [hlog]; symm
    exact sf_lin_stable_start ax ops wf self hfresh h_RoundsStartAtOne _ (Or.inr ⟨_, _, rfl, hv⟩)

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
  unveil_named [genesis_present, no_genesis_loop, no_from_genesis, vertex_round_pos, vertex_round_le_max, genesis_edge_iff, edge_round, edge_src, edge_dst, children_nonempty, log_committed, correct_vertex_le_round] (assumptions := [vertex_set_ext, vertex_empty, vertex_insert, vertex_remove, vertex_choice, subdag_vertices, descendant_domain, descendant_children, descendant_equation, descendant_read, previous_round, previous_candidates, remaining_vertices, order_graph, order_value, linear_graph, linear_total, linear_select, linear_read, NodeIndexBounded, NodeIndexInjective, dag_start_genesis, dag_start_vertex, dag_start_edge, dag_start_other_edges, dag_start_from_genesis, dag_advance_genesis, dag_advance_vertex, dag_advance_genesis_edges, dag_advance_edge, dag_advance_from_genesis, RoundsStartAtOne, QuorumMinusByzantineIsBlocking, BlockingSetsIntersectQuorums])
  have ops : SfOps th := ⟨h_dag_start_genesis, h_dag_start_vertex, h_dag_start_edge, h_dag_start_other_edges, h_dag_start_from_genesis, h_dag_advance_genesis, h_dag_advance_vertex, h_dag_advance_genesis_edges, h_dag_advance_edge, h_dag_advance_from_genesis⟩
  have wf : SfWF th st.graph := ⟨h_genesis_present, h_no_genesis_loop, h_no_from_genesis, h_vertex_round_pos, h_vertex_round_le_max, h_genesis_edge_iff, h_edge_round, h_edge_src, h_edge_dst, h_children_nonempty⟩
  have ax : SfAx th := ⟨h_vertex_set_ext, h_vertex_empty, h_vertex_insert, h_vertex_remove, h_vertex_choice, h_subdag_vertices, h_descendant_domain, h_descendant_children, h_descendant_equation, h_descendant_read, h_previous_round, h_previous_candidates, h_remaining_vertices, h_order_graph, h_order_value, h_linear_graph, by convert h_linear_total, by convert h_linear_select, by convert h_linear_read, h_NodeIndexBounded, h_NodeIndexInjective⟩
  intro hself r hr1 hrmax hr1' hfresh hd hq _ N hN hne
  obtain ⟨K, hK, hv, ⟨Q, hQ, hQe⟩, hlog⟩ := h_log_committed N hN hne
  have hnd : ∃ n, n ∈ d := by
    obtain ⟨n, hn1, hn2⟩ := h_BlockingSetsIntersectQuorums _ _ (h_QuorumMinusByzantineIsBlocking d hq) hq
    exact ⟨n, hn2⟩
  refine ⟨K, hK, ?_, ⟨Q, hQ, ?_⟩, ?_⟩
  · rw [h_dag_advance_vertex]; exact Or.inl hv
  · intro M hM; rw [h_dag_advance_edge]; exact Or.inl (hQe M hM)
  · rw [hlog]; symm
    exact sf_lin_stable_advance ax ops wf self r d hfresh hd hnd (by omega) hrmax _ (Or.inr ⟨_, _, rfl, hv⟩)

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
  unveil_named [genesis_present, no_genesis_loop, no_from_genesis, vertex_round_pos, vertex_round_le_max, genesis_edge_iff, edge_round, edge_src, edge_dst, children_nonempty, log_committed, correct_vertex_le_round] (assumptions := [vertex_set_ext, vertex_empty, vertex_insert, vertex_remove, vertex_choice, subdag_vertices, descendant_domain, descendant_children, descendant_equation, descendant_read, previous_round, previous_candidates, remaining_vertices, order_graph, order_value, linear_graph, linear_total, linear_select, linear_read, NodeIndexBounded, NodeIndexInjective, dag_start_genesis, dag_start_vertex, dag_start_edge, dag_start_other_edges, dag_start_from_genesis, dag_advance_genesis, dag_advance_vertex, dag_advance_genesis_edges, dag_advance_edge, dag_advance_from_genesis, RoundsStartAtOne])
  have ops : SfOps th := ⟨h_dag_start_genesis, h_dag_start_vertex, h_dag_start_edge, h_dag_start_other_edges, h_dag_start_from_genesis, h_dag_advance_genesis, h_dag_advance_vertex, h_dag_advance_genesis_edges, h_dag_advance_edge, h_dag_advance_from_genesis⟩
  have wf : SfWF th st.graph := ⟨h_genesis_present, h_no_genesis_loop, h_no_from_genesis, h_vertex_round_pos, h_vertex_round_le_max, h_genesis_edge_iff, h_edge_round, h_edge_src, h_edge_dst, h_children_nonempty⟩
  have ax : SfAx th := ⟨h_vertex_set_ext, h_vertex_empty, h_vertex_insert, h_vertex_remove, h_vertex_choice, h_subdag_vertices, h_descendant_domain, h_descendant_children, h_descendant_equation, h_descendant_read, h_previous_round, h_previous_candidates, h_remaining_vertices, h_order_graph, h_order_value, h_linear_graph, by convert h_linear_total, by convert h_linear_select, by convert h_linear_read, h_NodeIndexBounded, h_NodeIndexInjective⟩
  intro hself hmax hfresh N hN hne
  obtain ⟨K, hK, hv, ⟨Q, hQ, hQe⟩, hlog⟩ := h_log_committed N hN hne
  refine ⟨K, hK, ?_, ⟨Q, hQ, ?_⟩, ?_⟩
  · rw [h_dag_start_vertex]; exact Or.inl hv
  · intro M hM; rw [h_dag_start_other_edges]; exact hQe M hM
  · rw [hlog]; symm
    exact sf_lin_stable_start ax ops wf self hfresh hmax _ (Or.inr ⟨_, _, rfl, hv⟩)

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
  unveil_named [genesis_present, no_genesis_loop, no_from_genesis, vertex_round_pos, vertex_round_le_max, genesis_edge_iff, edge_round, edge_src, edge_dst, children_nonempty, log_committed, correct_vertex_le_round] (assumptions := [vertex_set_ext, vertex_empty, vertex_insert, vertex_remove, vertex_choice, subdag_vertices, descendant_domain, descendant_children, descendant_equation, descendant_read, previous_round, previous_candidates, remaining_vertices, order_graph, order_value, linear_graph, linear_total, linear_select, linear_read, NodeIndexBounded, NodeIndexInjective, dag_start_genesis, dag_start_vertex, dag_start_edge, dag_start_other_edges, dag_start_from_genesis, dag_advance_genesis, dag_advance_vertex, dag_advance_genesis_edges, dag_advance_edge, dag_advance_from_genesis, RoundsStartAtOne, QuorumMinusByzantineIsBlocking, BlockingSetsIntersectQuorums])
  have ops : SfOps th := ⟨h_dag_start_genesis, h_dag_start_vertex, h_dag_start_edge, h_dag_start_other_edges, h_dag_start_from_genesis, h_dag_advance_genesis, h_dag_advance_vertex, h_dag_advance_genesis_edges, h_dag_advance_edge, h_dag_advance_from_genesis⟩
  have wf : SfWF th st.graph := ⟨h_genesis_present, h_no_genesis_loop, h_no_from_genesis, h_vertex_round_pos, h_vertex_round_le_max, h_genesis_edge_iff, h_edge_round, h_edge_src, h_edge_dst, h_children_nonempty⟩
  have ax : SfAx th := ⟨h_vertex_set_ext, h_vertex_empty, h_vertex_insert, h_vertex_remove, h_vertex_choice, h_subdag_vertices, h_descendant_domain, h_descendant_children, h_descendant_equation, h_descendant_read, h_previous_round, h_previous_candidates, h_remaining_vertices, h_order_graph, h_order_value, h_linear_graph, by convert h_linear_total, by convert h_linear_select, by convert h_linear_read, h_NodeIndexBounded, h_NodeIndexInjective⟩
  intro hself hr0 r hr1 hrmax hrlt hd hq _ _ _
  have hfresh : th.hasVertex st.graph self r = false := by
    by_contra h
    have := h_correct_vertex_le_round self r hself (by simpa using h)
    omega
  have h2 : 2 ≤ r := by omega
  have hnd : ∃ n, n ∈ d := by
    obtain ⟨n, hn1, hn2⟩ := h_BlockingSetsIntersectQuorums _ _ (h_QuorumMinusByzantineIsBlocking d hq) hq
    exact ⟨n, hn2⟩
  have stab := fun v hv => sf_lin_stable_advance ax ops wf self r d hfresh hd hnd h2 hrmax v hv
  have hold : ∀ N ∉ th.byz, ¬st.logOf N = [] →
      ∃ K, 1 ≤ K ∧ th.hasVertex (th.advanceDag st.graph self r d) (th.leader K) K = true ∧
        (∃ Q, th.isQuorum Q = true ∧ ∀ M ∈ Q, th.hasEdge (th.advanceDag st.graph self r d) M (K + 1) (th.leader K) K = true) ∧
        st.logOf N = th.linearValue (th.advanceDag st.graph self r d) (Vertex.mk (th.leader K) K) := by
    intro N hN hne
    obtain ⟨K, hK, hv, ⟨Q, hQ, hQe⟩, hlog⟩ := h_log_committed N hN hne
    refine ⟨K, hK, ?_, ⟨Q, hQ, ?_⟩, ?_⟩
    · rw [h_dag_advance_vertex]; exact Or.inl hv
    · intro M hM; rw [h_dag_advance_edge]; exact Or.inl (hQe M hM)
    · rw [hlog]; symm
      exact stab _ (Or.inr ⟨_, _, rfl, hv⟩)
  split_ifs with hc
  · intro N hN hne
    by_cases hsN : self = N
    · rw [if_pos hsN]
      obtain ⟨hr2, s, hs, hsq⟩ := hc
      have hsne : ∃ n, n ∈ s := by
        obtain ⟨n, hn1, hn2⟩ := h_BlockingSetsIntersectQuorums _ _ (h_QuorumMinusByzantineIsBlocking s hsq) hsq
        exact ⟨n, hn2⟩
      obtain ⟨n0, hn0⟩ := hsne
      have he0 := ((hs n0).1 hn0).2
      rw [h_dag_advance_edge] at he0
      have hold0 : th.hasEdge st.graph n0 (r - 1) (th.leader (r - 2)) (r - 2) = true := by
        rcases he0 with he0 | ⟨_, h3, _⟩
        · exact he0
        · omega
      have hv0 := h_edge_dst _ _ _ _ hold0
      have hK1 : r - 2 + 1 = r - 1 := by omega
      refine ⟨r - 2, by omega, ?_, ⟨s, hsq, ?_⟩, ?_⟩
      · rw [h_dag_advance_vertex]; exact Or.inl hv0
      · intro M hM
        rw [hK1]
        exact ((hs M).1 hM).2
      · exact (stab _ (Or.inr ⟨_, _, rfl, hv0⟩)).symm
    · rw [if_neg hsN] at hne ⊢
      exact hold N hN hne
  · exact hold

@[veil]
theorem CorrectNodeAdvance_Agreement (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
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
        (@Agreement ρ σ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [Agreement, log_committed, committed_leader_next, committed_reach2, genesis_present, no_genesis_loop, no_from_genesis, vertex_round_pos, vertex_round_le_max, genesis_edge_iff, edge_round, edge_src, edge_dst, children_nonempty] (assumptions := [vertex_set_ext, vertex_empty, vertex_insert, vertex_remove, vertex_choice, subdag_vertices, descendant_domain, descendant_children, descendant_equation, descendant_read, previous_round, previous_candidates, remaining_vertices, order_graph, order_value, linear_graph, linear_total, linear_select, linear_read, NodeIndexBounded, NodeIndexInjective, dag_advance_edge, QuorumMinusByzantineIsBlocking, BlockingSetsIntersectQuorums, nset_mem_diff])
  have wf : SfWF th st.graph := by
    unfold SfWF
    exact ⟨h_genesis_present, h_no_genesis_loop, h_no_from_genesis, h_vertex_round_pos, h_vertex_round_le_max, h_genesis_edge_iff, h_edge_round, h_edge_src, h_edge_dst, h_children_nonempty⟩
  have ax : SfAx th := by
    unfold SfAx
    refine ⟨h_vertex_set_ext, h_vertex_empty, h_vertex_insert, h_vertex_remove, h_vertex_choice, h_subdag_vertices, h_descendant_domain, h_descendant_children, h_descendant_equation, h_descendant_read, h_previous_round, h_previous_candidates, h_remaining_vertices, h_order_graph, h_order_value, h_linear_graph, ?_, ?_, ?_, h_NodeIndexBounded, h_NodeIndexInjective⟩
    · convert h_linear_total
    · convert h_linear_select
    · convert h_linear_read
  intro hself _ r hr1 hrmax hlt hd hq _ _ _
  split_ifs with hc
  · obtain ⟨hr2, s, hs, hsq⟩ := hc
    have hsub : r - 2 + 1 = r - 1 := by omega
    have hQ : ∀ M ∈ s, th.hasEdge st.graph M (r - 2 + 1) (th.leader (r - 2)) (r - 2) = true := by
      intro M hM
      rw [hsub]
      have hM' := ((hs M).1 hM).2
      rcases (h_dag_advance_edge _ _ _ _ _ _ _ _).1 hM' with h | ⟨_, h, _⟩
      · exact h
      · omega
    obtain ⟨M0, -, hM0⟩ := h_BlockingSetsIntersectQuorums _ _ (h_QuorumMinusByzantineIsBlocking s hsq) hsq
    have hLb : th.hasVertex st.graph (th.leader (r - 2)) (r - 2) = true := h_edge_dst _ _ _ _ (hQ M0 hM0)
    have hb1 : 1 ≤ r - 2 := by omega
    have key : ∀ n, n ∉ th.byz → st.logOf n ≠ [] → ∀ i, i < (th.linearValue st.graph (Vertex.mk (th.leader (r-2)) (r-2))).length → i < (st.logOf n).length → (th.linearValue st.graph (Vertex.mk (th.leader (r-2)) (r-2)))[i]? = (st.logOf n)[i]? := by
      intro n hn hne i h1 h2
      obtain ⟨K, hK1, hLK, ⟨Q, hQq, hQe⟩, hlog⟩ := h_log_committed n hn hne
      rw [hlog] at h2 ⊢
      exact sf_committed_compat ax wf (r-2) K hb1 hK1 hLb hLK (h_committed_leader_next s _ hb1 hsq hQ) (h_committed_reach2 s _ hsq hQ) (h_committed_leader_next Q K hK1 hQq hQe) (h_committed_reach2 Q K hQq hQe) i h1 h2
    intro n1 n2 h1 h2 i hi1 hi2
    by_cases e1 : self = n1
    · by_cases e2 : self = n2
      · simp only [if_pos e1, if_pos e2]
      · simp only [if_pos e1, if_neg e2] at hi1 hi2 ⊢
        exact key n2 h2 (List.ne_nil_of_length_pos (by omega)) i hi1 hi2
    · by_cases e2 : self = n2
      · simp only [if_neg e1, if_pos e2] at hi1 hi2 ⊢
        exact (key n1 h1 (List.ne_nil_of_length_pos (by omega)) i hi2 hi1).symm
      · simp only [if_neg e1, if_neg e2] at hi1 hi2 ⊢
        exact h_Agreement n1 n2 h1 h2 i hi1 hi2
  · exact h_Agreement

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
  unveil_named [Liveness, committed_leader_next, committed_reach2, gst_rounds_filled, gst_edges_to_correct, correct_vertex_le_round, genesis_present, no_genesis_loop, no_from_genesis, vertex_round_pos, vertex_round_le_max, genesis_edge_iff, edge_round, edge_src, edge_dst, children_nonempty] (assumptions := [vertex_set_ext, vertex_empty, vertex_insert, vertex_remove, vertex_choice, subdag_vertices, descendant_domain, descendant_children, descendant_equation, descendant_read, previous_round, previous_candidates, remaining_vertices, order_graph, order_value, linear_graph, linear_total, linear_select, linear_read, NodeIndexBounded, NodeIndexInjective, dag_advance_edge, CorrectNodesFormQuorum, QuorumsAreMonotone, QuorumMinusByzantineIsBlocking, BlockingSetsIntersectQuorums, AllNodesContainsEveryNode, nset_mem_diff])
  have wf : SfWF th st.graph := by
    unfold SfWF
    exact ⟨h_genesis_present, h_no_genesis_loop, h_no_from_genesis, h_vertex_round_pos, h_vertex_round_le_max, h_genesis_edge_iff, h_edge_round, h_edge_src, h_edge_dst, h_children_nonempty⟩
  have ax : SfAx th := by
    unfold SfAx
    refine ⟨h_vertex_set_ext, h_vertex_empty, h_vertex_insert, h_vertex_remove, h_vertex_choice, h_subdag_vertices, h_descendant_domain, h_descendant_children, h_descendant_equation, h_descendant_read, h_previous_round, h_previous_candidates, h_remaining_vertices, h_order_graph, h_order_value, h_linear_graph, ?_, ?_, ?_, h_NodeIndexBounded, h_NodeIndexInjective⟩
    · convert h_linear_total
    · convert h_linear_select
    · convert h_linear_read
  intro hself _ r hr1 hrmax hlt hd hq hgst _ _
  have votes : ∀ R, 1 ≤ R → th.gst ≤ R → th.leader R ∉ th.byz → (∀ M, M ∉ th.byz → th.hasVertex st.graph M (R + 1) = true) →
      (∀ M ∈ th.allNodes \ th.byz, th.hasEdge st.graph M (R + 1) (th.leader R) R = true) ∧ th.hasVertex st.graph (th.leader R) R = true := by
    intro R hR1 hRg hLc hall
    have e : ∀ M, M ∉ th.byz → th.hasEdge st.graph M (R + 1) (th.leader R) R = true := by
      intro M hM
      have h0 := h_gst_edges_to_correct M (R + 1) (th.leader R) hM (by omega) (by omega) (hall M hM) hLc
      simpa using h0
    exact ⟨fun M hM => e M (Finset.mem_sdiff.1 hM).2, h_edge_dst _ _ _ _ (e self hself)⟩
  have hallA : ∀ R, th.gst ≤ R → R + 2 ≤ st.roundOf self → ∀ M, M ∉ th.byz → th.hasVertex st.graph M (R + 1) = true := by
    intro R hRg hRr M hM
    have hv := h_gst_rounds_filled self (R + 2) hself (by omega) (by omega) hRr
    have he := h_gst_edges_to_correct self (R + 2) M hself (by omega) (by omega) hv hM
    have h0 := h_edge_dst _ _ _ _ he
    simpa using h0
  have caseB : ∀ R, th.gst ≤ R → R + 2 ≤ r → st.roundOf self < R + 2 → r = R + 2 ∧ ∀ M, M ∉ th.byz → M ∈ d := by
    intro R hRg hRr hlt2
    have hin : ∀ M, M ∉ th.byz → M ∈ d := fun M hM => hgst (by omega) M (h_AllNodesContainsEveryNode M) hM
    have h0 := h_correct_vertex_le_round self (r - 1) hself (hd self (hin self hself))
    have h1 : r - 1 < R + 2 := Nat.lt_of_le_of_lt h0 hlt2
    refine ⟨?_, hin⟩
    omega
  have hallB : ∀ R, r = R + 2 → (∀ M, M ∉ th.byz → M ∈ d) → ∀ M, M ∉ th.byz → th.hasVertex st.graph M (R + 1) = true := by
    intro R hrR hin M hM
    have h0 := hd M (hin M hM)
    rw [hrR] at h0
    simpa using h0
  have commitB : ∀ R, 1 ≤ R → th.gst ≤ R → th.leader R ∉ th.byz → r = R + 2 → (∀ M, M ∉ th.byz → M ∈ d) →
      (2 < r ∧ ∃ s, (∀ n, n ∈ s ↔ n ∈ d ∧ th.hasEdge (th.advanceDag st.graph self r d) n (r - 1) (th.leader (r - 2)) (r - 2) = true) ∧ th.isQuorum s = true) := by
    intro R hR1 hRg hLc hrR hin
    obtain ⟨hv, -⟩ := votes R hR1 hRg hLc (hallB R hrR hin)
    subst hrR
    refine ⟨by omega, d.filter (fun n => th.hasEdge (th.advanceDag st.graph self (R + 2) d) n (R + 2 - 1) (th.leader (R + 2 - 2)) (R + 2 - 2) = true), fun n => Finset.mem_filter, ?_⟩
    refine h_QuorumsAreMonotone _ _ ?_ h_CorrectNodesFormQuorum
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨hin x (Finset.mem_sdiff.1 hx).2, ?_⟩
    rw [h_dag_advance_edge]
    left
    have e1 : R + 2 - 1 = R + 1 := by omega
    have e2 : R + 2 - 2 = R := by omega
    rw [e1, e2]
    exact hv x hx
  split_ifs with hc
  · obtain ⟨hr2, s, hs, hsq⟩ := hc
    have hsub : r - 2 + 1 = r - 1 := by omega
    have hQ : ∀ M ∈ s, th.hasEdge st.graph M (r - 2 + 1) (th.leader (r - 2)) (r - 2) = true := by
      intro M hM
      rw [hsub]
      have hM' := ((hs M).1 hM).2
      rcases (h_dag_advance_edge _ _ _ _ _ _ _ _).1 hM' with h | ⟨_, h, _⟩
      · exact h
      · omega
    obtain ⟨M0, -, hM0⟩ := h_BlockingSetsIntersectQuorums _ _ (h_QuorumMinusByzantineIsBlocking s hsq) hsq
    have hLb : th.hasVertex st.graph (th.leader (r - 2)) (r - 2) = true := h_edge_dst _ _ _ _ (hQ M0 hM0)
    intro R hR1 hRmax hRg hLc n hn hRn
    by_cases e : self = n
    · rw [if_pos e] at hRn
      simp only [if_pos e]
      have hall : ∀ M, M ∉ th.byz → th.hasVertex st.graph M (R + 1) = true := by
        by_cases hA : R + 2 ≤ st.roundOf self
        · exact hallA R hRg hA
        · obtain ⟨hrR, hin⟩ := caseB R hRg hRn (Nat.lt_of_not_le hA)
          exact hallB R hrR hin
      obtain ⟨hv, hLR⟩ := votes R hR1 hRg hLc hall
      exact sf_live_mem ax wf R (r - 2) hR1 (by omega) hLR hLb (h_committed_leader_next _ R hR1 h_CorrectNodesFormQuorum hv) (h_committed_reach2 _ R h_CorrectNodesFormQuorum hv)
    · rw [if_neg e] at hRn
      simp only [if_neg e]
      exact h_Liveness R hR1 hRmax hRg hLc n hn hRn
  · intro R hR1 hRmax hRg hLc n hn hRn
    by_cases e : self = n
    · rw [if_pos e] at hRn
      rw [← e]
      by_cases hA : R + 2 ≤ st.roundOf self
      · exact h_Liveness R hR1 hRmax hRg hLc self hself hA
      · obtain ⟨hrR, hin⟩ := caseB R hRg hRn (Nat.lt_of_not_le hA)
        exact absurd (commitB R hR1 hRg hLc hrR hin) hc
    · rw [if_neg e] at hRn
      exact h_Liveness R hR1 hRmax hRg hLc n hn hRn
end InVeilProofs

#shrink_vc_premises "results/ablation/premise-selection/proofs/sailfish-bft-consensus-premises-off/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end DagConsensusSailfish
