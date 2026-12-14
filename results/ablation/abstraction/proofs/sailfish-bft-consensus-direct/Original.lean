import VeilRefinement.TLA.FinSetOfTSet
import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSet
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

-- lemma module sf_basics
section
theorem sf_vertex_mk_ne_genesis {node : Type} (n : node) (r : Nat) :
    Vertex.mk n r ≠ (Vertex.genesis : Vertex node) := by
  intro h; cases h

theorem sf_quorum_nonempty {node : Type} [DecidableEq node]
    {dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_qb : ∀ (q : Finset node), th.isQuorum q = true → th.isBlocking (q \ th.byz) = true)
    (h_bq : ∀ (b q : Finset node), th.isBlocking b = true → th.isQuorum q = true → ∃ n ∈ b, n ∈ q)
    (q : Finset node) (hq : th.isQuorum q = true) : ∃ n, n ∈ q ∧ n ∉ th.byz := by
  obtain ⟨n, hn1, hn2⟩ := h_bq _ _ (h_qb q hq) hq
  exact ⟨n, hn2, (Finset.mem_sdiff.mp hn1).2⟩
end

-- lemma module sf_fin
section
theorem sf_vertexset_of_finset {node : Type} [DecidableEq node] {dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_vertex_empty : ∀ (x : Vertex node), th.vertexMem x th.emptyVertices = false)
    (h_vertex_insert : ∀ (s : vertexSet) (x y : Vertex node),
        th.vertexMem x (th.insertVertex s y) = true ↔ th.vertexMem x s = true ∨ x = y)
    (F : Finset (Vertex node)) :
    ∃ s : vertexSet, ∀ x, th.vertexMem x s = true ↔ x ∈ F := by
  classical
  refine Finset.induction_on F ?_ ?_
  · exact ⟨th.emptyVertices, fun x => by simp [h_vertex_empty]⟩
  · intro a F _ ih
    obtain ⟨s, hs⟩ := ih
    exact ⟨th.insertVertex s a, fun x => by rw [h_vertex_insert, hs, Finset.mem_insert]; tauto⟩

theorem sf_vertex_universe {node : Type} [DecidableEq node] {dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_NodeIndexBounded : ∀ (n : node), th.nodeIndex n < th.nodeCount)
    (h_NodeIndexInjective : ∀ (n m : node), th.nodeIndex n = th.nodeIndex m → n = m)
    (B : Nat) :
    ∃ U : Finset (Vertex node), Vertex.genesis ∈ U ∧ ∀ (n : node) (r : Nat), r ≤ B → Vertex.mk n r ∈ U := by
  classical
  let g : Nat → Nat → Vertex node := fun r i =>
    if h : ∃ n, th.nodeIndex n = i then Vertex.mk (Classical.choose h) r else Vertex.genesis
  have hg : ∀ (n : node) r, g r (th.nodeIndex n) = Vertex.mk n r := by
    intro n r
    have h : ∃ m, th.nodeIndex m = th.nodeIndex n := ⟨n, rfl⟩
    dsimp only [g]
    rw [dif_pos h, h_NodeIndexInjective _ _ (Classical.choose_spec h)]
  have hmem : ∀ (n : node) r, Vertex.mk n r ∈ (Finset.range th.nodeCount).image (g r) := by
    intro n r
    rw [Finset.mem_image]
    exact ⟨th.nodeIndex n, Finset.mem_range.mpr (h_NodeIndexBounded n), hg n r⟩
  induction B with
  | zero =>
    refine ⟨insert Vertex.genesis ((Finset.range th.nodeCount).image (g 0)), Finset.mem_insert_self _ _, ?_⟩
    intro n r hr
    have : r = 0 := by omega
    subst this
    exact Finset.mem_insert_of_mem (hmem n 0)
  | succ B ih =>
    obtain ⟨U, hU1, hU2⟩ := ih
    refine ⟨U ∪ (Finset.range th.nodeCount).image (g (B+1)), Finset.mem_union_left _ hU1, ?_⟩
    intro n r hr
    rcases Nat.lt_or_ge r (B+1) with h | h
    · exact Finset.mem_union_left _ (hU2 n r (by omega))
    · have : r = B + 1 := by omega
      subst this
      exact Finset.mem_union_right _ (hmem n _)
end

-- lemma module sf_linexist
section
theorem sf_order_exists {node : Type} [DecidableEq node] {dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_order_graph : ∀ (s : vertexSet) (q : List (Vertex node)), th.orderGraph s q = true ↔
      ((∀ (x : Vertex node), th.vertexMem x s = false) ∧ q = []) ∨
      ((∃ x, th.vertexMem x s = true) ∧ ∃ earlierLog,
        th.orderGraph (th.removeVertex s (th.chooseVertex s)) earlierLog = true ∧
        q = earlierLog ++ [th.chooseVertex s]))
    (h_vertex_remove : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.removeVertex s y) = true ↔ th.vertexMem x s = true ∧ ¬ x = y)
    (h_vertex_choice : ∀ (s : vertexSet) (x : Vertex node),
      th.vertexMem x s = true → th.vertexMem (th.chooseVertex s) s = true)
    (F : Finset (Vertex node)) :
    ∀ (s : vertexSet), (∀ x, th.vertexMem x s = true → x ∈ F) → ∃ q, th.orderGraph s q = true := by
  have key : ∀ N : Nat, ∀ s : vertexSet, (∀ x, th.vertexMem x s = true → x ∈ F) →
      (F.filter (fun x => th.vertexMem x s = true)).card = N → ∃ q, th.orderGraph s q = true := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro s hF hN
      by_cases hne : ∃ x, th.vertexMem x s = true
      · obtain ⟨x0, hx0⟩ := hne
        have hc := h_vertex_choice s x0 hx0
        have hF' : ∀ x, th.vertexMem x (th.removeVertex s (th.chooseVertex s)) = true → x ∈ F := by
          intro x hx
          exact hF x ((h_vertex_remove _ _ _).mp hx).1
        have hlt : (F.filter (fun x => th.vertexMem x (th.removeVertex s (th.chooseVertex s)) = true)).card < N := by
          rw [← hN]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨th.chooseVertex s, ?_, ?_⟩
            · rw [Finset.mem_filter]; exact ⟨hF _ hc, hc⟩
            · rw [Finset.mem_filter]
              intro h
              exact ((h_vertex_remove _ _ _).mp h.2).2 rfl
          · intro x hx
            rw [Finset.mem_filter] at hx ⊢
            exact ⟨hx.1, ((h_vertex_remove _ _ _).mp hx.2).1⟩
        obtain ⟨q', hq'⟩ := ih _ hlt _ hF' rfl
        refine ⟨q' ++ [th.chooseVertex s], ?_⟩
        rw [h_order_graph]
        exact Or.inr ⟨⟨x0, hx0⟩, q', hq', rfl⟩
      · refine ⟨[], ?_⟩
        rw [h_order_graph]
        left
        refine ⟨?_, rfl⟩
        intro x
        by_contra h
        exact hne ⟨x, by simpa using h⟩
  intro s hF
  exact key _ s hF rfl
end

-- lemma module sf_core
section
theorem sf_order_unique {node : Type} [DecidableEq node] {dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_order_graph : ∀ (s : vertexSet) (q : List (Vertex node)),
      th.orderGraph s q = true ↔
        ((∀ (x : Vertex node), th.vertexMem x s = false) ∧ q = []) ∨
        ((∃ x, th.vertexMem x s = true) ∧
          ∃ earlierLog, th.orderGraph (th.removeVertex s (th.chooseVertex s)) earlierLog = true ∧
            q = earlierLog ++ [th.chooseVertex s]))
    (s : vertexSet) (q1 q2 : List (Vertex node))
    (h1 : th.orderGraph s q1 = true) (h2 : th.orderGraph s q2 = true) : q1 = q2 := by
  suffices H : ∀ n (s : vertexSet) (q1 q2 : List (Vertex node)), q1.length = n →
      th.orderGraph s q1 = true → th.orderGraph s q2 = true → q1 = q2 from H _ s q1 q2 rfl h1 h2
  intro n
  induction n with
  | zero =>
    intro s q1 q2 hl h1 h2
    rw [h_order_graph] at h1 h2
    rcases h1 with ⟨he1, rfl⟩ | ⟨_, e1, _, rfl⟩
    · rcases h2 with ⟨_, rfl⟩ | ⟨⟨x, hx⟩, _⟩
      · rfl
      · simp [he1 x] at hx
    · simp at hl
  | succ n ih =>
    intro s q1 q2 hl h1 h2
    rw [h_order_graph] at h1 h2
    rcases h1 with ⟨he1, rfl⟩ | ⟨⟨y, hy⟩, e1, he1, rfl⟩
    · simp at hl
    · rcases h2 with ⟨he2, rfl⟩ | ⟨_, e2, he2, rfl⟩
      · simp [he2 y] at hy
      · have hl' : e1.length = n := by simpa using hl
        have := ih _ e1 e2 hl' he1 he2
        rw [this]

theorem sf_linear_unique {node : Type} [DecidableEq node] {dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_order_graph : ∀ (s : vertexSet) (q : List (Vertex node)),
      th.orderGraph s q = true ↔
        ((∀ (x : Vertex node), th.vertexMem x s = false) ∧ q = []) ∨
        ((∃ x, th.vertexMem x s = true) ∧
          ∃ earlierLog, th.orderGraph (th.removeVertex s (th.chooseVertex s)) earlierLog = true ∧
            q = earlierLog ++ [th.chooseVertex s]))
    (h_linear_graph : ∀ (g : dagStore) (v : Vertex node) (q : List (Vertex node)),
      th.linearGraph g v q = true ↔
        ((v = Vertex.genesis ∧ th.hasGenesis g = true) ∨
          ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
        ((v = Vertex.genesis ∧ q = []) ∨
          (¬ v = Vertex.genesis ∧
            ∃ earlierLog, th.linearGraph g (th.chooseVertex (th.previousCandidates g v)) earlierLog = true ∧
              ∃ x, th.orderGraph (th.remainingVertices g v) x = true ∧
                q = earlierLog ++ x ++ [v])))
    (g : dagStore) (v : Vertex node) (q1 q2 : List (Vertex node))
    (h1 : th.linearGraph g v q1 = true) (h2 : th.linearGraph g v q2 = true) : q1 = q2 := by
  suffices H : ∀ n (v : Vertex node) (q1 q2 : List (Vertex node)), q1.length ≤ n →
      th.linearGraph g v q1 = true → th.linearGraph g v q2 = true → q1 = q2 from H _ v q1 q2 le_rfl h1 h2
  intro n
  induction n with
  | zero =>
    intro v q1 q2 hl h1 h2
    rw [h_linear_graph] at h1 h2
    obtain ⟨_, h1⟩ := h1
    obtain ⟨_, h2⟩ := h2
    rcases h1 with ⟨hv1, rfl⟩ | ⟨_, e1, _, x1, _, rfl⟩
    · rcases h2 with ⟨_, rfl⟩ | ⟨hv2, _⟩
      · rfl
      · exact absurd hv1 hv2
    · simp at hl
  | succ n ih =>
    intro v q1 q2 hl h1 h2
    rw [h_linear_graph] at h1 h2
    obtain ⟨_, h1⟩ := h1
    obtain ⟨_, h2⟩ := h2
    rcases h1 with ⟨hv1, rfl⟩ | ⟨hv1, e1, he1, x1, hx1, rfl⟩
    · rcases h2 with ⟨_, rfl⟩ | ⟨hv2, _⟩
      · rfl
      · exact absurd hv1 hv2
    · rcases h2 with ⟨hv2, rfl⟩ | ⟨_, e2, he2, x2, hx2, rfl⟩
      · exact absurd hv2 hv1
      · have hxx : x1 = x2 := sf_order_unique th h_order_graph _ x1 x2 hx1 hx2
        subst hxx
        have hl' : e1.length ≤ n := by simp at hl; omega
        have := ih _ e1 e2 hl' he1 he2
        rw [this]

theorem sf_prev_leader {node : Type} [DecidableEq node] {dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_vertex_choice : ∀ (s : vertexSet) (x : Vertex node),
      th.vertexMem x s = true → th.vertexMem (th.chooseVertex s) s = true)
    (h_previous_candidates : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.previousCandidates g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
          (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨ ∃ n, x = Vertex.mk n (th.previousRound g v)))
    (h_previous_round : ∀ (g : dagStore) (v : Vertex node),
      (∀ (r bnd : ℕ), (v = Vertex.genesis ∧ bnd = 0 ∨ ∃ n, v = Vertex.mk n bnd) → r < bnd →
        ∀ (x : Vertex node), th.vertexMem x (th.subdagVertices g v) = true →
          (x = Vertex.genesis ∨ ∃ r', 0 < r' ∧ x = Vertex.mk (th.leader r') r') →
          (x = Vertex.genesis ∧ r = 0 ∨ ∃ n, x = Vertex.mk n r) →
          (∀ (k bnd2 : ℕ), (v = Vertex.genesis ∧ bnd2 = 0 ∨ ∃ n, v = Vertex.mk n bnd2) → k < bnd2 →
            ∀ (x4 : Vertex node), th.vertexMem x4 (th.subdagVertices g v) = true →
              (x4 = Vertex.genesis ∨ ∃ r', 0 < r' ∧ x4 = Vertex.mk (th.leader r') r') →
              (x4 = Vertex.genesis ∧ k = 0 ∨ ∃ n, x4 = Vertex.mk n k) → k ≤ r) →
          (∃ bound, (v = Vertex.genesis ∧ bound = 0 ∨ ∃ n, v = Vertex.mk n bound) ∧
              th.previousRound g v < bound ∧
              ∃ x, th.vertexMem x (th.subdagVertices g v) = true ∧
                (x = Vertex.genesis ∨ ∃ r', 0 < r' ∧ x = Vertex.mk (th.leader r') r') ∧
                (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨ ∃ n, x = Vertex.mk n (th.previousRound g v))) ∧
          ∀ (k bnd3 : ℕ), (v = Vertex.genesis ∧ bnd3 = 0 ∨ ∃ n, v = Vertex.mk n bnd3) → k < bnd3 →
            ∀ (x5 : Vertex node), th.vertexMem x5 (th.subdagVertices g v) = true →
              (x5 = Vertex.genesis ∨ ∃ r', 0 < r' ∧ x5 = Vertex.mk (th.leader r') r') →
              (x5 = Vertex.genesis ∧ k = 0 ∨ ∃ n, x5 = Vertex.mk n k) → k ≤ th.previousRound g v))
    (g : dagStore) (n : node) (b a : Nat) (x : Vertex node)
    (hx : th.vertexMem x (th.subdagVertices g (Vertex.mk n b)) = true)
    (hxl : (x = Vertex.genesis ∧ a = 0) ∨ (0 < a ∧ x = Vertex.mk (th.leader a) a))
    (hab : a < b) :
    a ≤ th.previousRound g (Vertex.mk n b) ∧ th.previousRound g (Vertex.mk n b) < b ∧
    th.vertexMem (th.chooseVertex (th.previousCandidates g (Vertex.mk n b)))
        (th.subdagVertices g (Vertex.mk n b)) = true ∧
    ((th.chooseVertex (th.previousCandidates g (Vertex.mk n b)) = Vertex.genesis ∧
        th.previousRound g (Vertex.mk n b) = 0) ∨
     (0 < th.previousRound g (Vertex.mk n b) ∧
        th.chooseVertex (th.previousCandidates g (Vertex.mk n b)) =
          Vertex.mk (th.leader (th.previousRound g (Vertex.mk n b))) (th.previousRound g (Vertex.mk n b)))) := by
  classical
  have hxl' : (x = Vertex.genesis ∨ ∃ r', 0 < r' ∧ x = Vertex.mk (th.leader r') r') := by
    rcases hxl with ⟨h, _⟩ | ⟨h0, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, h0, h⟩
  have hxr : (x = Vertex.genesis ∧ a = 0 ∨ ∃ n, x = Vertex.mk n a) := by
    rcases hxl with ⟨h, h2⟩ | ⟨h0, h⟩
    · exact Or.inl ⟨h, h2⟩
    · exact Or.inr ⟨_, h⟩
  let P : Nat → Prop := fun k => k < b ∧ ∃ y, th.vertexMem y (th.subdagVertices g (Vertex.mk n b)) = true ∧
    (y = Vertex.genesis ∨ ∃ r', 0 < r' ∧ y = Vertex.mk (th.leader r') r') ∧
    (y = Vertex.genesis ∧ k = 0 ∨ ∃ n, y = Vertex.mk n k)
  have hPa : P a := ⟨hab, x, hx, hxl', hxr⟩
  have hj0P : P (Nat.findGreatest P b) := Nat.findGreatest_spec (P := P) hab.le hPa
  have hmax : ∀ k, P k → k ≤ Nat.findGreatest P b := fun k hk => Nat.le_findGreatest hk.1.le hk
  obtain ⟨hj0b, y, hy1, hy2, hy3⟩ := hj0P
  have hv : ∀ bnd, (Vertex.mk n b = Vertex.genesis ∧ bnd = 0 ∨ ∃ m, Vertex.mk n b = Vertex.mk m bnd) → bnd = b := by
    intro bnd h
    rcases h with ⟨h, _⟩ | ⟨m, h⟩
    · cases h
    · simp at h; exact h.2.symm
  have hv' : (Vertex.mk n b = Vertex.genesis ∧ b = 0 ∨ ∃ m, Vertex.mk n b = Vertex.mk m b) := Or.inr ⟨n, rfl⟩
  obtain ⟨⟨bound, hbd, hlt, y2, hy2m, hy2l, hy2r⟩, hgr⟩ := h_previous_round g (Vertex.mk n b)
    (Nat.findGreatest P b) b hv' hj0b y hy1 hy2 hy3
    (by
      intro k bnd2 hb2 hk x4 h41 h42 h43
      have := hv bnd2 hb2
      subst this
      exact hmax k ⟨hk, x4, h41, h42, h43⟩)
  have hbb := hv bound hbd
  subst hbb
  have hja : a ≤ th.previousRound g (Vertex.mk n bound) :=
    hgr a bound hv' hab x hx hxl' hxr
  have hcm : th.vertexMem y2 (th.previousCandidates g (Vertex.mk n bound)) = true :=
    (h_previous_candidates _ _ _).2 ⟨hy2m, hy2l, hy2r⟩
  have hch := h_vertex_choice _ y2 hcm
  obtain ⟨hp1, hp2, hp3⟩ := (h_previous_candidates _ _ _).1 hch
  refine ⟨hja, hlt, hp1, ?_⟩
  rcases hp2 with hp2 | ⟨r', hr', hp2⟩
  · left
    refine ⟨hp2, ?_⟩
    rcases hp3 with ⟨_, h⟩ | ⟨m, h⟩
    · exact h
    · rw [hp2] at h; cases h
  · right
    rcases hp3 with ⟨h, _⟩ | ⟨m, h⟩
    · rw [hp2] at h; cases h
    · rw [hp2] at h
      simp at h
      obtain ⟨h1, h2⟩ := h
      subst h2
      refine ⟨hr', ?_⟩
      rw [hp2]
end

-- lemma module sf_linexist_dev
section
theorem sf_lin_value {node : Type} [DecidableEq node] {dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_order_graph : ∀ (s : vertexSet) (q : List (Vertex node)), th.orderGraph s q = true ↔
      ((∀ (x : Vertex node), th.vertexMem x s = false) ∧ q = []) ∨
      ((∃ x, th.vertexMem x s = true) ∧ ∃ earlierLog,
        th.orderGraph (th.removeVertex s (th.chooseVertex s)) earlierLog = true ∧
        q = earlierLog ++ [th.chooseVertex s]))
    (h_order_value : ∀ (s : vertexSet) (x : List (Vertex node)),
      th.orderGraph s x = true → th.orderGraph s (th.orderValue s) = true)
    (h_vertex_remove : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.removeVertex s y) = true ↔ th.vertexMem x s = true ∧ ¬ x = y)
    (h_vertex_choice : ∀ (s : vertexSet) (x : Vertex node),
      th.vertexMem x s = true → th.vertexMem (th.chooseVertex s) s = true)
    (h_remaining_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.remainingVertices g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
        th.vertexMem x (th.subdagVertices g (th.chooseVertex (th.previousCandidates g v))) = false ∧
        ¬ x = v)
    (h_linear_graph : ∀ (g : dagStore) (v : Vertex node) (q : List (Vertex node)),
      th.linearGraph g v q = true ↔
        (v = Vertex.genesis ∧ th.hasGenesis g = true ∨
          ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
        (v = Vertex.genesis ∧ q = [] ∨
          ¬ v = Vertex.genesis ∧
            ∃ earlierLog, th.linearGraph g (th.chooseVertex (th.previousCandidates g v)) earlierLog = true ∧
              ∃ x, th.orderGraph (th.remainingVertices g v) x = true ∧
                q = earlierLog ++ x ++ [v]))
    (h_linear_total : ∀ (g : dagStore),
      (∀ (v : Vertex node),
        (v = Vertex.genesis ∧ th.hasGenesis g = true ∨
          ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
        ∃ q, th.linearGraph g v q = true) →
      ∃ f, ∀ (v : Vertex node),
        (v = Vertex.genesis ∧ th.hasGenesis g = true ∨
          ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
        th.linearAt g f v =
          if v = Vertex.genesis then []
          else th.linearAt g f (th.chooseVertex (th.previousCandidates g v)) ++
            th.orderValue (th.remainingVertices g v) ++ [v])
    (h_linear_select : ∀ (g : dagStore) (x : linearTable),
      (∀ (v : Vertex node),
        (v = Vertex.genesis ∧ th.hasGenesis g = true ∨
          ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
        th.linearAt g x v =
          if v = Vertex.genesis then []
          else th.linearAt g x (th.chooseVertex (th.previousCandidates g v)) ++
            th.orderValue (th.remainingVertices g v) ++ [v]) →
      ∀ (v : Vertex node),
        (v = Vertex.genesis ∧ th.hasGenesis g = true ∨
          ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
        th.linearAt g (th.chosenLinear g) v =
          if v = Vertex.genesis then []
          else th.linearAt g (th.chosenLinear g) (th.chooseVertex (th.previousCandidates g v)) ++
            th.orderValue (th.remainingVertices g v) ++ [v])
    (h_linear_read : ∀ (g : dagStore) (v : Vertex node) (x : linearTable),
      (∀ (v : Vertex node),
        (v = Vertex.genesis ∧ th.hasGenesis g = true ∨
          ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) →
        th.linearAt g x v =
          if v = Vertex.genesis then []
          else th.linearAt g x (th.chooseVertex (th.previousCandidates g v)) ++
            th.orderValue (th.remainingVertices g v) ++ [v]) →
      th.linearValue g v = th.linearAt g (th.chosenLinear g) v)
    (g : dagStore) (B : Nat) (U : Finset (Vertex node))
    (hU0 : Vertex.genesis ∈ U) (hU : ∀ (n : node) (r : Nat), r ≤ B → Vertex.mk n r ∈ U)
    (C : Vertex node → Vertex node → Prop)
    (hC : ∀ p q, C p q ↔ ∃ (n : node) (r : Nat), p = Vertex.mk n r ∧
      ((q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true) ∨
        ∃ (m : node) (k : Nat), q = Vertex.mk m k ∧ th.hasEdge g n r m k = true))
    (hSub : ∀ v x, th.vertexMem x (th.subdagVertices g v) = true ↔ Relation.ReflTransGen C v x)
    (hPL : ∀ (n : node) (b a : Nat) (x : Vertex node),
      th.vertexMem x (th.subdagVertices g (Vertex.mk n b)) = true →
      ((x = Vertex.genesis ∧ a = 0) ∨ (0 < a ∧ x = Vertex.mk (th.leader a) a)) →
      a < b →
      a ≤ th.previousRound g (Vertex.mk n b) ∧ th.previousRound g (Vertex.mk n b) < b ∧
      th.vertexMem (th.chooseVertex (th.previousCandidates g (Vertex.mk n b)))
        (th.subdagVertices g (Vertex.mk n b)) = true ∧
      ((th.chooseVertex (th.previousCandidates g (Vertex.mk n b)) = Vertex.genesis ∧
          th.previousRound g (Vertex.mk n b) = 0) ∨
       (0 < th.previousRound g (Vertex.mk n b) ∧
          th.chooseVertex (th.previousCandidates g (Vertex.mk n b)) =
            Vertex.mk (th.leader (th.previousRound g (Vertex.mk n b))) (th.previousRound g (Vertex.mk n b)))))
    (w_gen : th.hasGenesis g = true)
    (w_ed : ∀ (n m : node) (r k : Nat), th.hasEdge g n r m k = true → th.hasVertex g m k = true)
    (w_b : ∀ (n : node) (r : Nat), th.hasVertex g n r = true → r ≤ B)
    (w_pos : ∀ (n : node) (r : Nat), th.hasVertex g n r = true → 1 ≤ r)
    (w_r1 : ∀ (n : node), th.hasVertex g n 1 = true → th.hasGenesisEdge g n 1 = true)
    (w_cn : ∀ (n : node) (r : Nat), th.hasVertex g n r = true → 2 ≤ r →
      ∃ m, th.hasEdge g n r m (r - 1) = true) :
    ∀ (n : node) (k : Nat), th.hasVertex g n k = true →
      th.linearGraph g (Vertex.mk n k) (th.linearValue g (Vertex.mk n k)) = true := by
  have hne_gen : ∀ (n : node) (r : Nat), ¬ (Vertex.mk n r : Vertex node) = Vertex.genesis := by
    intro n r h; cases h
  have h_geninsub : ∀ k (n : node), th.hasVertex g n k = true →
      Relation.ReflTransGen C (Vertex.mk n k) Vertex.genesis := by
    intro k
    induction k with
    | zero => intro n hv; have := w_pos n 0 hv; omega
    | succ k ih =>
      intro n hv
      by_cases hk : k = 0
      · subst hk
        exact Relation.ReflTransGen.single ((hC _ _).mpr ⟨n, 1, rfl, Or.inl ⟨rfl, w_r1 n hv⟩⟩)
      · obtain ⟨m, hm⟩ := w_cn n (k+1) hv (by omega)
        simp only [Nat.add_sub_cancel] at hm
        have hstep : C (Vertex.mk n (k+1)) (Vertex.mk m k) :=
          (hC _ _).mpr ⟨n, k+1, rfl, Or.inr ⟨m, k, rfl, hm⟩⟩
        exact Relation.ReflTransGen.head hstep (ih m (w_ed _ _ _ _ hm))
  have h_sub_stored : ∀ v x, Relation.ReflTransGen C v x →
      v = x ∨ x = Vertex.genesis ∨ ∃ (m : node) (k : Nat), x = Vertex.mk m k ∧ th.hasVertex g m k = true := by
    intro v x h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hstep _ =>
      right
      obtain ⟨n, r, -, hq⟩ := (hC _ _).mp hstep
      rcases hq with ⟨hq, _⟩ | ⟨m, k, hq, he⟩
      · exact Or.inl hq
      · exact Or.inr ⟨m, k, hq, w_ed _ _ _ _ he⟩
  have h_gen_lin : th.linearGraph g Vertex.genesis [] = true :=
    (h_linear_graph _ _ _).mpr ⟨Or.inl ⟨rfl, w_gen⟩, Or.inl ⟨rfl, rfl⟩⟩
  have h_step : ∀ k (n : node), th.hasVertex g n k = true →
      (th.chooseVertex (th.previousCandidates g (Vertex.mk n k)) = Vertex.genesis ∨
        ∃ (m : node) (j : Nat), th.chooseVertex (th.previousCandidates g (Vertex.mk n k)) = Vertex.mk m j ∧
          j < k ∧ th.hasVertex g m j = true) ∧
      ∃ q, th.orderGraph (th.remainingVertices g (Vertex.mk n k)) q = true := by
    intro k n hv
    have hk := w_pos n k hv
    have hsub : th.vertexMem Vertex.genesis (th.subdagVertices g (Vertex.mk n k)) = true :=
      (hSub _ _).mpr (h_geninsub k n hv)
    obtain ⟨hj1, hj2, hpmem, hpl⟩ := hPL n k 0 Vertex.genesis hsub (Or.inl ⟨rfl, rfl⟩) (by omega)
    refine ⟨?_, ?_⟩
    · rcases hpl with ⟨hp, _⟩ | ⟨hj0, hp⟩
      · exact Or.inl hp
      · right
        refine ⟨th.leader (th.previousRound g (Vertex.mk n k)), th.previousRound g (Vertex.mk n k), hp, hj2, ?_⟩
        rcases h_sub_stored _ _ ((hSub _ _).mp hpmem) with h | h | ⟨m, j', h, hvm⟩
        · rw [hp] at h
          injection h with h1 h2
          omega
        · rw [hp] at h; cases h
        · rw [hp] at h
          injection h with h1 h2
          subst h1 h2
          exact hvm
    · apply sf_order_exists th h_order_graph h_vertex_remove h_vertex_choice U
      intro x hx
      obtain ⟨hxs, _, hxv⟩ := (h_remaining_vertices _ _ _).mp hx
      rcases h_sub_stored _ _ ((hSub _ _).mp hxs) with h | h | ⟨m, r, h, hvm⟩
      · exact absurd h.symm hxv
      · rw [h]; exact hU0
      · rw [h]; exact hU m r (w_b m r hvm)
  have h_all_exists : ∀ k (n : node), th.hasVertex g n k = true →
      ∃ q, th.linearGraph g (Vertex.mk n k) q = true := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro n hv
      obtain ⟨hp, q2, hq2⟩ := h_step k n hv
      have h1 : ∃ q1, th.linearGraph g (th.chooseVertex (th.previousCandidates g (Vertex.mk n k))) q1 = true := by
        rcases hp with hp | ⟨m, j, hp, hjk, hvm⟩
        · rw [hp]; exact ⟨_, h_gen_lin⟩
        · rw [hp]; exact ih j hjk m hvm
      obtain ⟨q1, hq1⟩ := h1
      exact ⟨q1 ++ q2 ++ [Vertex.mk n k], (h_linear_graph _ _ _).mpr
        ⟨Or.inr ⟨n, k, rfl, hv⟩, Or.inr ⟨hne_gen n k, q1, hq1, q2, hq2, rfl⟩⟩⟩
  obtain ⟨f, hf⟩ := h_linear_total g (by
    intro v hv
    rcases hv with ⟨hv, _⟩ | ⟨n, r, hv, hvx⟩
    · rw [hv]; exact ⟨[], h_gen_lin⟩
    · rw [hv]; exact h_all_exists r n hvx)
  have hc := h_linear_select g f hf
  have h_all_val : ∀ k (n : node), th.hasVertex g n k = true →
      th.linearGraph g (Vertex.mk n k) (th.linearAt g (th.chosenLinear g) (Vertex.mk n k)) = true := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro n hv
      obtain ⟨hp, q2, hq2⟩ := h_step k n hv
      have hcv := hc (Vertex.mk n k) (Or.inr ⟨n, k, rfl, hv⟩)
      rw [if_neg (hne_gen n k)] at hcv
      have h1 : th.linearGraph g (th.chooseVertex (th.previousCandidates g (Vertex.mk n k)))
          (th.linearAt g (th.chosenLinear g) (th.chooseVertex (th.previousCandidates g (Vertex.mk n k)))) = true := by
        rcases hp with hp | ⟨m, j, hp, hjk, hvm⟩
        · rw [hp]
          have hg := hc Vertex.genesis (Or.inl ⟨rfl, w_gen⟩)
          rw [if_pos rfl] at hg
          rw [hg]; exact h_gen_lin
        · rw [hp]; exact ih j hjk m hvm
      rw [hcv]
      exact (h_linear_graph _ _ _).mpr ⟨Or.inr ⟨n, k, rfl, hv⟩, Or.inr ⟨hne_gen n k, _, h1, _,
        h_order_value _ _ hq2, rfl⟩⟩
  intro n k hv
  rw [h_linear_read g (Vertex.mk n k) f hf]
  exact h_all_val k n hv
end

-- lemma module sf_subdag
section
theorem sf_child_iff_edge {node : Type} [DecidableEq node] {dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable) (g : dagStore)
    (w_gen : th.hasGenesis g = true)
    (w_loop : th.genesisLoop g = false)
    (w_fg : ∀ (n : node) (r : Nat), th.fromGenesis g n r = false)
    (w_ed : ∀ (n m : node) (r k : Nat), th.hasEdge g n r m k = true → th.hasVertex g m k = true)
    (p q : Vertex node) :
    ((q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
     (p = Vertex.genesis ∧ (q = Vertex.genesis ∧ th.genesisLoop g = true ∨
        ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
      ∃ n r, p = Vertex.mk n r ∧ (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
        ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)))
    ↔ (∃ (n : node) (r : Nat), p = Vertex.mk n r ∧
        ((q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true) ∨
         ∃ (m : node) (k : Nat), q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)) := by
  constructor
  · rintro ⟨_, (⟨_, (⟨_, h⟩ | ⟨m, k, _, h⟩)⟩ | h)⟩
    · simp [w_loop] at h
    · simp [w_fg] at h
    · exact h
  · rintro ⟨n, r, rfl, h⟩
    refine ⟨?_, Or.inr ⟨n, r, rfl, h⟩⟩
    rcases h with ⟨rfl, _⟩ | ⟨m, k, rfl, h⟩
    · exact Or.inl ⟨rfl, w_gen⟩
    · exact Or.inr ⟨m, k, rfl, w_ed _ _ _ _ h⟩

theorem sf_subdag_iff {node : Type} [DecidableEq node] {dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_NodeIndexBounded : ∀ (n : node), th.nodeIndex n < th.nodeCount)
    (h_NodeIndexInjective : ∀ (n m : node), th.nodeIndex n = th.nodeIndex m → n = m)
    (h_vertex_empty : ∀ (x : Vertex node), th.vertexMem x th.emptyVertices = false)
    (h_vertex_insert : ∀ (s : vertexSet) (x y : Vertex node),
        th.vertexMem x (th.insertVertex s y) = true ↔ th.vertexMem x s = true ∨ x = y)
    (h_subdag_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = false →
        (th.vertexMem x (th.subdagVertices g v) = true ↔
          ∀ (s : vertexSet), th.vertexMem v s = true →
            (∀ (p q : Vertex node), th.vertexMem p s = true →
              (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) →
              (p = Vertex.genesis ∧ (q = Vertex.genesis ∧ th.genesisLoop g = true ∨
                  ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
                ∃ n r, p = Vertex.mk n r ∧ (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                  ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)) →
              th.vertexMem q s = true) →
            th.vertexMem x s = true))
    (h_descendant_domain : ∀ (g : dagStore) (v x : Vertex node), th.useDescendantEquations g = true →
      (th.vertexMem x (th.descendantDomain g v) = true ↔
        (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∨ x = v))
    (h_descendant_children : ∀ (g : dagStore) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.childrenOfSet g s) = true ↔
          ∃ p, th.vertexMem p s = true ∧
            (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
            (p = Vertex.genesis ∧ (x = Vertex.genesis ∧ th.genesisLoop g = true ∨
                ∃ m k, x = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
              ∃ n r, p = Vertex.mk n r ∧ (x = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                ∃ m k, x = Vertex.mk m k ∧ th.hasEdge g n r m k = true))))
    (h_descendant_equation : ∀ (g : dagStore) (v : Vertex node) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
      (∀ (p : Vertex node), th.vertexMem p s = true → th.vertexMem p (th.descendantDomain g v) = true) →
      (th.vertexMem x (th.descendants g (th.descendantDomain g v) s) = true ↔
        (∃ p, th.vertexMem p s = true) ∧
          (th.vertexMem x (th.childrenOfSet g s) = true ∨
           th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.childrenOfSet g s)) = true)))
    (h_descendant_read : ∀ (g : dagStore) (v x : Vertex node), th.useDescendantEquations g = true →
      (th.vertexMem x (th.subdagVertices g v) = true ↔
        x = v ∨ th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.insertVertex th.emptyVertices v)) = true))
    (g : dagStore) (B : Nat)
    (w_gen : th.hasGenesis g = true)
    (w_loop : th.genesisLoop g = false)
    (w_fg : ∀ (n : node) (r : Nat), th.fromGenesis g n r = false)
    (w_gev : ∀ (n : node) (r : Nat), th.hasGenesisEdge g n r = true → th.hasVertex g n r = true)
    (w_ger : ∀ (n : node) (r : Nat), th.hasGenesisEdge g n r = true → r = 1)
    (w_es : ∀ (n m : node) (r k : Nat), th.hasEdge g n r m k = true → th.hasVertex g n r = true)
    (w_ed : ∀ (n m : node) (r k : Nat), th.hasEdge g n r m k = true → th.hasVertex g m k = true)
    (w_er : ∀ (n m : node) (r k : Nat), th.hasEdge g n r m k = true → k + 1 = r)
    (w_b : ∀ (n : node) (r : Nat), th.hasVertex g n r = true → r ≤ B)
    (v x : Vertex node) :
    th.vertexMem x (th.subdagVertices g v) = true ↔
      Relation.ReflTransGen (fun p q : Vertex node => ∃ (n : node) (r : Nat), p = Vertex.mk n r ∧
        ((q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true) ∨
         ∃ (m : node) (k : Nat), q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)) v x := by
  classical
  set C : Vertex node → Vertex node → Prop := fun p q => ∃ (n : node) (r : Nat), p = Vertex.mk n r ∧
        ((q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true) ∨
         ∃ (m : node) (k : Nat), q = Vertex.mk m k ∧ th.hasEdge g n r m k = true) with hCdef
  have hCE := sf_child_iff_edge th g w_gen w_loop w_fg w_ed
  cases hU : th.useDescendantEquations g
  · constructor
    · intro hx
      obtain ⟨U, hUg, hUm⟩ := sf_vertex_universe th h_NodeIndexBounded h_NodeIndexInjective B
      have hreach : ∀ y, Relation.ReflTransGen C v y → y ∈ insert v U := by
        intro y hy
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hy with rfl | hT
        · exact Finset.mem_insert_self _ _
        · obtain ⟨b, _, n, r, _, hb⟩ := Relation.TransGen.tail'_iff.mp hT
          apply Finset.mem_insert_of_mem
          rcases hb with ⟨rfl, _⟩ | ⟨m, k, rfl, he⟩
          · exact hUg
          · exact hUm m k (w_b m k (w_ed _ _ _ _ he))
      obtain ⟨s, hs⟩ := sf_vertexset_of_finset th h_vertex_empty h_vertex_insert
        ((insert v U).filter (fun y => Relation.ReflTransGen C v y))
      have hs' : ∀ y, th.vertexMem y s = true ↔ Relation.ReflTransGen C v y := by
        intro y; rw [hs, Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hreach y h, h⟩⟩
      have := (h_subdag_vertices g v x hU).mp hx s ((hs' v).mpr Relation.ReflTransGen.refl)
        (fun p q hp hdv harc => (hs' q).mpr
          (Relation.ReflTransGen.tail ((hs' p).mp hp) ((hCE p q).mp ⟨hdv, harc⟩)))
      exact (hs' x).mp this
    · intro hR
      rw [h_subdag_vertices g v x hU]
      intro s hv hcl
      induction hR with
      | refl => exact hv
      | tail _ hC ih =>
        have h2 := (hCE _ _).mpr hC
        exact hcl _ _ ih h2.1 h2.2
  · have hch : ∀ s y, th.vertexMem y (th.childrenOfSet g s) = true ↔
        ∃ p, th.vertexMem p s = true ∧ C p y := by
      intro s y
      rw [h_descendant_children g s y hU]
      exact exists_congr (fun p => and_congr_right (fun _ => hCE p y))
    have hchD : ∀ s p, th.vertexMem p (th.childrenOfSet g s) = true →
        th.vertexMem p (th.descendantDomain g v) = true := by
      intro s p hp
      rw [h_descendant_children g s p hU] at hp
      obtain ⟨_, _, hdv, _⟩ := hp
      exact (h_descendant_domain g v p hU).mpr (Or.inl hdv)
    have step : ∀ s, (∀ p, th.vertexMem p s = true → th.vertexMem p (th.descendantDomain g v) = true) →
        (∀ y, th.vertexMem y (th.descendants g (th.descendantDomain g v) (th.childrenOfSet g s)) = true ↔
            ∃ c, th.vertexMem c (th.childrenOfSet g s) = true ∧ Relation.TransGen C c y) →
        ∀ y, th.vertexMem y (th.descendants g (th.descendantDomain g v) s) = true ↔
            ∃ p, th.vertexMem p s = true ∧ Relation.TransGen C p y := by
      intro s hsD ih y
      rw [h_descendant_equation g v s y hU hsD, hch, ih]
      constructor
      · rintro ⟨_, ⟨p, hp, hC⟩ | ⟨c, hc, hT⟩⟩
        · exact ⟨p, hp, Relation.TransGen.single hC⟩
        · obtain ⟨p, hp, hC⟩ := (hch s c).mp hc
          exact ⟨p, hp, Relation.TransGen.head hC hT⟩
      · rintro ⟨p, hp, hT⟩
        refine ⟨⟨p, hp⟩, ?_⟩
        obtain ⟨b, hb, hbx⟩ := Relation.TransGen.head'_iff.mp hT
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hbx with rfl | hT'
        · exact Or.inl ⟨p, hp, hb⟩
        · exact Or.inr ⟨b, (hch s b).mpr ⟨p, hp, hb⟩, hT'⟩
    have key : ∀ N s, (∀ p, th.vertexMem p s = true → th.vertexMem p (th.descendantDomain g v) = true) →
        (∀ p, th.vertexMem p s = true → ∀ n r, p = Vertex.mk n r → r < N) →
        ∀ y, th.vertexMem y (th.descendants g (th.descendantDomain g v) s) = true ↔
            ∃ p, th.vertexMem p s = true ∧ Relation.TransGen C p y := by
      intro N
      induction N with
      | zero =>
        intro s hsD hsN
        have hnone : ∀ c, th.vertexMem c (th.childrenOfSet g s) = true → False := by
          intro c hc
          obtain ⟨p, hp, n, r, rfl, _⟩ := (hch s c).mp hc
          have := hsN _ hp n r rfl
          omega
        apply step s hsD
        intro y
        rw [h_descendant_equation g v _ y hU (hchD s)]
        constructor
        · rintro ⟨⟨c, hc⟩, _⟩
          exact (hnone c hc).elim
        · rintro ⟨c, hc, _⟩
          exact (hnone c hc).elim
      | succ N ih =>
        intro s hsD hsN
        apply step s hsD
        apply ih _ (hchD s)
        intro c hc m k hck
        obtain ⟨p, hp, n, r, rfl, hb⟩ := (hch s c).mp hc
        have := hsN _ hp n r rfl
        rcases hb with ⟨h1, _⟩ | ⟨m', k', h1, he⟩
        · rw [h1] at hck; cases hck
        · rw [h1] at hck
          injection hck with _ hk
          have := w_er _ _ _ _ he
          omega
    obtain ⟨N, hN⟩ : ∃ N, ∀ (n : node) (r : Nat), v = Vertex.mk n r → r < N := by
      match v with
      | Vertex.genesis => exact ⟨0, fun n r h => by cases h⟩
      | Vertex.mk n0 r0 => exact ⟨r0 + 1, fun n r h => by injection h with _ h2; omega⟩
    have hins : ∀ p, th.vertexMem p (th.insertVertex th.emptyVertices v) = true ↔ p = v := by
      intro p; rw [h_vertex_insert, h_vertex_empty]; simp
    rw [h_descendant_read g v x hU, key N (th.insertVertex th.emptyVertices v)
      (fun p hp => by rw [(hins p).mp hp]; exact (h_descendant_domain g v v hU).mpr (Or.inr rfl))
      (fun p hp => by rw [(hins p).mp hp]; exact hN) x, Relation.reflTransGen_iff_eq_or_transGen]
    constructor
    · rintro (h | ⟨p, hp, hT⟩)
      · exact Or.inl h
      · rw [(hins p).mp hp] at hT; exact Or.inr hT
    · rintro (h | hT)
      · exact Or.inl h
      · exact Or.inr ⟨v, (hins v).mpr rfl, hT⟩
end

-- lemma module sf_chain
section
theorem sf_subdag_lower {node : Type} [DecidableEq node] {dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_vertex_empty : ∀ (x : Vertex node), th.vertexMem x th.emptyVertices = false)
    (h_vertex_insert : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.insertVertex s y) = true ↔ th.vertexMem x s = true ∨ x = y)
    (h_subdag_vertices : ∀ (g : dagStore) (v x : Vertex node), th.useDescendantEquations g = false →
      (th.vertexMem x (th.subdagVertices g v) = true ↔
        ∀ (s : vertexSet), th.vertexMem v s = true →
          (∀ (p q : Vertex node), th.vertexMem p s = true →
            ((q = Vertex.genesis ∧ th.hasGenesis g = true) ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            ((p = Vertex.genesis ∧ ((q = Vertex.genesis ∧ th.genesisLoop g = true) ∨
                ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true)) ∨
              ∃ n r, p = Vertex.mk n r ∧ ((q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true) ∨
                ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)) →
            th.vertexMem q s = true) →
          th.vertexMem x s = true))
    (h_descendant_domain : ∀ (g : dagStore) (v x : Vertex node), th.useDescendantEquations g = true →
      (th.vertexMem x (th.descendantDomain g v) = true ↔
        ((x = Vertex.genesis ∧ th.hasGenesis g = true) ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∨ x = v))
    (h_descendant_children : ∀ (g : dagStore) (s : vertexSet) (x : Vertex node), th.useDescendantEquations g = true →
      (th.vertexMem x (th.childrenOfSet g s) = true ↔
        ∃ p, th.vertexMem p s = true ∧
          ((x = Vertex.genesis ∧ th.hasGenesis g = true) ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
          ((p = Vertex.genesis ∧ ((x = Vertex.genesis ∧ th.genesisLoop g = true) ∨
              ∃ m k, x = Vertex.mk m k ∧ th.fromGenesis g m k = true)) ∨
            ∃ n r, p = Vertex.mk n r ∧ ((x = Vertex.genesis ∧ th.hasGenesisEdge g n r = true) ∨
              ∃ m k, x = Vertex.mk m k ∧ th.hasEdge g n r m k = true))))
    (h_descendant_equation : ∀ (g : dagStore) (v : Vertex node) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
      (∀ (p : Vertex node), th.vertexMem p s = true → th.vertexMem p (th.descendantDomain g v) = true) →
      (th.vertexMem x (th.descendants g (th.descendantDomain g v) s) = true ↔
        (∃ p, th.vertexMem p s = true) ∧
          (th.vertexMem x (th.childrenOfSet g s) = true ∨
            th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.childrenOfSet g s)) = true)))
    (h_descendant_read : ∀ (g : dagStore) (v x : Vertex node), th.useDescendantEquations g = true →
      (th.vertexMem x (th.subdagVertices g v) = true ↔
        x = v ∨ th.vertexMem x (th.descendants g (th.descendantDomain g v)
          (th.insertVertex th.emptyVertices v)) = true))
    (g : dagStore)
    (w_gen : th.hasGenesis g = true)
    (w_ed : ∀ (n m : node) (r k : Nat), th.hasEdge g n r m k = true → th.hasVertex g m k = true)
    (v x : Vertex node)
    (hpath : Relation.ReflTransGen (fun (p q : Vertex node) => ∃ (n : node) (r : Nat), p = Vertex.mk n r ∧
      ((q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true) ∨
        ∃ (m : node) (k : Nat), q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)) v x) :
    th.vertexMem x (th.subdagVertices g v) = true := by
  have hChild : ∀ p q : Vertex node, (∃ (n : node) (r : Nat), p = Vertex.mk n r ∧
      ((q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true) ∨
        ∃ (m : node) (k : Nat), q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)) →
      (((q = Vertex.genesis ∧ th.hasGenesis g = true) ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
      ((p = Vertex.genesis ∧ ((q = Vertex.genesis ∧ th.genesisLoop g = true) ∨
              ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true)) ∨
            ∃ n r, p = Vertex.mk n r ∧ ((q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true) ∨
              ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true))) := by
    rintro p q ⟨n, r, rfl, h | ⟨m, k, rfl, h⟩⟩
    · obtain ⟨rfl, h⟩ := h
      exact ⟨Or.inl ⟨rfl, w_gen⟩, Or.inr ⟨n, r, rfl, Or.inl ⟨rfl, h⟩⟩⟩
    · exact ⟨Or.inr ⟨m, k, rfl, w_ed n m r k h⟩, Or.inr ⟨n, r, rfl, Or.inr ⟨m, k, rfl, h⟩⟩⟩
  by_cases hu : th.useDescendantEquations g = true
  · rw [h_descendant_read g v x hu]
    have key : ∀ (v : Vertex node) (p y : Vertex node), Relation.TransGen (fun (p q : Vertex node) => ∃ (n : node) (r : Nat), p = Vertex.mk n r ∧
      ((q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true) ∨
        ∃ (m : node) (k : Nat), q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)) p y →
        ∀ s : vertexSet, (∀ q, th.vertexMem q s = true → th.vertexMem q (th.descendantDomain g v) = true) →
          th.vertexMem p s = true → th.vertexMem y (th.descendants g (th.descendantDomain g v) s) = true := by
      intro v p y h
      induction h using Relation.TransGen.head_induction_on with
      | single hpy =>
        rename_i a
        intro s hs hps
        rw [h_descendant_equation g v s _ hu hs]
        refine ⟨⟨a, hps⟩, Or.inl ?_⟩
        rw [h_descendant_children g s _ hu]
        obtain ⟨hdv, hda⟩ := hChild _ _ hpy
        exact ⟨a, hps, hdv, hda⟩
      | head hpy htr ih =>
        rename_i a c
        intro s hs hps
        rw [h_descendant_equation g v s _ hu hs]
        obtain ⟨hdv, hda⟩ := hChild _ _ hpy
        have hcs : th.vertexMem c (th.childrenOfSet g s) = true := by
          rw [h_descendant_children g s _ hu]
          exact ⟨a, hps, hdv, hda⟩
        have hsub : ∀ q, th.vertexMem q (th.childrenOfSet g s) = true →
            th.vertexMem q (th.descendantDomain g v) = true := by
          intro q hq
          rw [h_descendant_children g s _ hu] at hq
          obtain ⟨p', _, hdq, _⟩ := hq
          exact (h_descendant_domain g v q hu).2 (Or.inl hdq)
        exact ⟨⟨a, hps⟩, Or.inr (ih _ hsub hcs)⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hpath with h | htr
    · exact Or.inl h
    · right
      refine key v v x htr (th.insertVertex th.emptyVertices v) ?_ ?_
      · intro q hq
        rw [h_vertex_insert] at hq
        rcases hq with hq | hq
        · rw [h_vertex_empty] at hq; cases hq
        · rw [h_descendant_domain g v q hu]; exact Or.inr hq
      · rw [h_vertex_insert]; exact Or.inr rfl
  · have hu' : th.useDescendantEquations g = false := by simpa using hu
    rw [h_subdag_vertices g v x hu']
    intro s hv hcl
    induction hpath with
    | refl => exact hv
    | tail _ hstep ih =>
      obtain ⟨hdv, hda⟩ := hChild _ _ hstep
      exact hcl _ _ ih hdv hda

theorem sf_chain {node : Type} [DecidableEq node] {dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_vertex_empty : ∀ (x : Vertex node), th.vertexMem x th.emptyVertices = false)
    (h_vertex_insert : ∀ (s : vertexSet) (x y : Vertex node),
      th.vertexMem x (th.insertVertex s y) = true ↔ th.vertexMem x s = true ∨ x = y)
    (h_subdag_vertices : ∀ (g : dagStore) (v x : Vertex node), th.useDescendantEquations g = false →
      (th.vertexMem x (th.subdagVertices g v) = true ↔
        ∀ (s : vertexSet), th.vertexMem v s = true →
          (∀ (p q : Vertex node), th.vertexMem p s = true →
            ((q = Vertex.genesis ∧ th.hasGenesis g = true) ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) →
            ((p = Vertex.genesis ∧ ((q = Vertex.genesis ∧ th.genesisLoop g = true) ∨
                ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true)) ∨
              ∃ n r, p = Vertex.mk n r ∧ ((q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true) ∨
                ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)) →
            th.vertexMem q s = true) →
          th.vertexMem x s = true))
    (h_descendant_domain : ∀ (g : dagStore) (v x : Vertex node), th.useDescendantEquations g = true →
      (th.vertexMem x (th.descendantDomain g v) = true ↔
        ((x = Vertex.genesis ∧ th.hasGenesis g = true) ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∨ x = v))
    (h_descendant_children : ∀ (g : dagStore) (s : vertexSet) (x : Vertex node), th.useDescendantEquations g = true →
      (th.vertexMem x (th.childrenOfSet g s) = true ↔
        ∃ p, th.vertexMem p s = true ∧
          ((x = Vertex.genesis ∧ th.hasGenesis g = true) ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
          ((p = Vertex.genesis ∧ ((x = Vertex.genesis ∧ th.genesisLoop g = true) ∨
              ∃ m k, x = Vertex.mk m k ∧ th.fromGenesis g m k = true)) ∨
            ∃ n r, p = Vertex.mk n r ∧ ((x = Vertex.genesis ∧ th.hasGenesisEdge g n r = true) ∨
              ∃ m k, x = Vertex.mk m k ∧ th.hasEdge g n r m k = true))))
    (h_descendant_equation : ∀ (g : dagStore) (v : Vertex node) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
      (∀ (p : Vertex node), th.vertexMem p s = true → th.vertexMem p (th.descendantDomain g v) = true) →
      (th.vertexMem x (th.descendants g (th.descendantDomain g v) s) = true ↔
        (∃ p, th.vertexMem p s = true) ∧
          (th.vertexMem x (th.childrenOfSet g s) = true ∨
            th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.childrenOfSet g s)) = true)))
    (h_descendant_read : ∀ (g : dagStore) (v x : Vertex node), th.useDescendantEquations g = true →
      (th.vertexMem x (th.subdagVertices g v) = true ↔
        x = v ∨ th.vertexMem x (th.descendants g (th.descendantDomain g v)
          (th.insertVertex th.emptyVertices v)) = true))
    (h_vertex_choice : ∀ (s : vertexSet) (x : Vertex node),
      th.vertexMem x s = true → th.vertexMem (th.chooseVertex s) s = true)
    (h_previous_candidates : ∀ (g : dagStore) (v x : Vertex node),
      th.vertexMem x (th.previousCandidates g v) = true ↔
        th.vertexMem x (th.subdagVertices g v) = true ∧
          (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
          (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨ ∃ n, x = Vertex.mk n (th.previousRound g v)))
    (h_previous_round : ∀ (g : dagStore) (v : Vertex node),
      (∀ (r bnd : ℕ), (v = Vertex.genesis ∧ bnd = 0 ∨ ∃ n, v = Vertex.mk n bnd) → r < bnd →
        ∀ (x : Vertex node), th.vertexMem x (th.subdagVertices g v) = true →
          (x = Vertex.genesis ∨ ∃ r', 0 < r' ∧ x = Vertex.mk (th.leader r') r') →
          (x = Vertex.genesis ∧ r = 0 ∨ ∃ n, x = Vertex.mk n r) →
          (∀ (k bnd2 : ℕ), (v = Vertex.genesis ∧ bnd2 = 0 ∨ ∃ n, v = Vertex.mk n bnd2) → k < bnd2 →
            ∀ (x4 : Vertex node), th.vertexMem x4 (th.subdagVertices g v) = true →
              (x4 = Vertex.genesis ∨ ∃ r', 0 < r' ∧ x4 = Vertex.mk (th.leader r') r') →
              (x4 = Vertex.genesis ∧ k = 0 ∨ ∃ n, x4 = Vertex.mk n k) → k ≤ r) →
          (∃ bound, (v = Vertex.genesis ∧ bound = 0 ∨ ∃ n, v = Vertex.mk n bound) ∧
              th.previousRound g v < bound ∧
              ∃ x, th.vertexMem x (th.subdagVertices g v) = true ∧
                (x = Vertex.genesis ∨ ∃ r', 0 < r' ∧ x = Vertex.mk (th.leader r') r') ∧
                (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨ ∃ n, x = Vertex.mk n (th.previousRound g v))) ∧
          ∀ (k bnd3 : ℕ), (v = Vertex.genesis ∧ bnd3 = 0 ∨ ∃ n, v = Vertex.mk n bnd3) → k < bnd3 →
            ∀ (x5 : Vertex node), th.vertexMem x5 (th.subdagVertices g v) = true →
              (x5 = Vertex.genesis ∨ ∃ r', 0 < r' ∧ x5 = Vertex.mk (th.leader r') r') →
              (x5 = Vertex.genesis ∧ k = 0 ∨ ∃ n, x5 = Vertex.mk n k) → k ≤ th.previousRound g v))
    (h_linear_graph : ∀ (g : dagStore) (v : Vertex node) (q : List (Vertex node)),
      th.linearGraph g v q = true ↔
        ((v = Vertex.genesis ∧ th.hasGenesis g = true) ∨
          ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
        ((v = Vertex.genesis ∧ q = []) ∨
          (¬ v = Vertex.genesis ∧
            ∃ earlierLog, th.linearGraph g (th.chooseVertex (th.previousCandidates g v)) earlierLog = true ∧
              ∃ x, th.orderGraph (th.remainingVertices g v) x = true ∧
                q = earlierLog ++ x ++ [v])))
    (g : dagStore) (a : Nat) (ha : 1 ≤ a)
    (w_gen : th.hasGenesis g = true)
    (w_ed : ∀ (n m : node) (r k : Nat), th.hasEdge g n r m k = true → th.hasVertex g m k = true)
    (w_cn : ∀ (n : node) (r : Nat), th.hasVertex g n r = true → 2 ≤ r → ∃ m, th.hasEdge g n r m (r - 1) = true)
    (h1 : th.hasVertex g (th.leader (a+1)) (a+1) = true →
      th.hasEdge g (th.leader (a+1)) (a+1) (th.leader a) a = true)
    (h2 : ∀ n, th.hasVertex g n (a+2) = true →
      ∃ m, th.hasEdge g n (a+2) m (a+1) = true ∧ th.hasEdge g m (a+1) (th.leader a) a = true) :
    ∀ b q, a ≤ b → th.linearGraph g (Vertex.mk (th.leader b) b) q = true →
      ∃ q1, th.linearGraph g (Vertex.mk (th.leader a) a) q1 = true ∧ q1 <+: q := by
  have lower := sf_subdag_lower th h_vertex_empty h_vertex_insert h_subdag_vertices h_descendant_domain
    h_descendant_children h_descendant_equation h_descendant_read g w_gen w_ed
  have step : ∀ (n : node) (r : Nat) (m : node) (k : Nat), th.hasEdge g n r m k = true →
      (fun (p q : Vertex node) => ∃ (n : node) (r : Nat), p = Vertex.mk n r ∧
        ((q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true) ∨
          ∃ (m : node) (k : Nat), q = Vertex.mk m k ∧ th.hasEdge g n r m k = true))
        (Vertex.mk n r) (Vertex.mk m k) :=
    fun n r m k h => ⟨n, r, rfl, Or.inr ⟨m, k, rfl, h⟩⟩
  have reach : ∀ k, a + 2 ≤ k → ∀ n, th.hasVertex g n k = true →
      Relation.ReflTransGen (fun (p q : Vertex node) => ∃ (n : node) (r : Nat), p = Vertex.mk n r ∧
        ((q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true) ∨
          ∃ (m : node) (k : Nat), q = Vertex.mk m k ∧ th.hasEdge g n r m k = true))
        (Vertex.mk n k) (Vertex.mk (th.leader a) a) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro n hn
      obtain ⟨m, he1, he2⟩ := h2 n hn
      exact Relation.ReflTransGen.head (step _ _ _ _ he1) (Relation.ReflTransGen.single (step _ _ _ _ he2))
    | succ k hk ih =>
      intro n hn
      obtain ⟨m, he⟩ := w_cn n (k+1) hn (by omega)
      rw [Nat.add_sub_cancel] at he
      exact Relation.ReflTransGen.head (step _ _ _ _ he) (ih m (w_ed _ _ _ _ he))
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro q hab hlg
    rcases Nat.eq_or_lt_of_le hab with hab' | hab'
    · subst hab'
      exact ⟨q, hlg, List.prefix_refl q⟩
    · have hlg' := (h_linear_graph _ _ _).1 hlg
      obtain ⟨hdv, hrest⟩ := hlg'
      have hvb : th.hasVertex g (th.leader b) b = true := by
        rcases hdv with ⟨h, _⟩ | ⟨n, r, h, hv⟩
        · cases h
        · simp only [Vertex.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact hv
      have hmem : th.vertexMem (Vertex.mk (th.leader a) a)
          (th.subdagVertices g (Vertex.mk (th.leader b) b)) = true := by
        apply lower
        rcases Nat.lt_or_ge b (a + 2) with hb | hb
        · obtain rfl : b = a + 1 := by omega
          exact Relation.ReflTransGen.single (step _ _ _ _ (h1 hvb))
        · exact reach b hb _ hvb
      obtain ⟨hj1, hj2, hj3, hj4⟩ := sf_prev_leader th h_vertex_choice h_previous_candidates
        h_previous_round g (th.leader b) b a (Vertex.mk (th.leader a) a) hmem (Or.inr ⟨by omega, rfl⟩) hab'
      have hp : th.chooseVertex (th.previousCandidates g (Vertex.mk (th.leader b) b)) =
          Vertex.mk (th.leader (th.previousRound g (Vertex.mk (th.leader b) b)))
            (th.previousRound g (Vertex.mk (th.leader b) b)) := by
        rcases hj4 with ⟨_, h0⟩ | ⟨_, h⟩
        · omega
        · exact h
      rcases hrest with ⟨h, _⟩ | ⟨_, earlier, hearl, x, hx, hq⟩
      · cases h
      · rw [hp] at hearl
        obtain ⟨q1, hq1, hpre⟩ := ih _ hj2 earlier hj1 hearl
        refine ⟨q1, hq1, ?_⟩
        rw [hq]
        exact (hpre.trans (List.prefix_append _ _)).trans (List.prefix_append _ _)
end

-- lemma module sf_stable
section
theorem sf_rtg_congr {α : Type} (R R' : α → α → Prop) (S : α → Prop)
    (hS : ∀ p q, S p → R p q → S q) (hRR : ∀ p q, S p → (R' p q ↔ R p q))
    (w : α) (hw : S w) (x : α) :
    Relation.ReflTransGen R' w x ↔ Relation.ReflTransGen R w x := by
  constructor
  · intro h
    have : Relation.ReflTransGen R w x ∧ S x := by
      induction h with
      | refl => exact ⟨Relation.ReflTransGen.refl, hw⟩
      | tail _ hbc ih =>
        have h1 := (hRR _ _ ih.2).mp hbc
        exact ⟨ih.1.tail h1, hS _ _ ih.2 h1⟩
    exact this.1
  · intro h
    have : Relation.ReflTransGen R' w x ∧ S x := by
      induction h with
      | refl => exact ⟨Relation.ReflTransGen.refl, hw⟩
      | tail _ hbc ih =>
        exact ⟨ih.1.tail ((hRR _ _ ih.2).mpr hbc), hS _ _ ih.2 hbc⟩
    exact this.1

theorem sf_prev_round_congr {node : Type} [DecidableEq node] {dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_previous_round : ∀ (g : dagStore) (v : Vertex node),
      (∀ (x x_1 : ℕ), (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) → x < x_1 →
        ∀ (x_2 : Vertex node), th.vertexMem x_2 (th.subdagVertices g v) = true →
          (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
          (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
          (∀ (k x_3 : ℕ), (v = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, v = Vertex.mk n x_3) → k < x_3 →
            ∀ (x_4 : Vertex node), th.vertexMem x_4 (th.subdagVertices g v) = true →
              (x_4 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_4 = Vertex.mk (th.leader r) r) →
              (x_4 = Vertex.genesis ∧ k = 0 ∨ ∃ n, x_4 = Vertex.mk n k) → k ≤ x) →
          (∃ bound, (v = Vertex.genesis ∧ bound = 0 ∨ ∃ n, v = Vertex.mk n bound) ∧ th.previousRound g v < bound ∧
            ∃ x, th.vertexMem x (th.subdagVertices g v) = true ∧
              (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
              (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨ ∃ n, x = Vertex.mk n (th.previousRound g v))) ∧
          ∀ (k x : ℕ), (v = Vertex.genesis ∧ x = 0 ∨ ∃ n, v = Vertex.mk n x) → k < x →
            ∀ (x : Vertex node), th.vertexMem x (th.subdagVertices g v) = true →
              (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) →
              (x = Vertex.genesis ∧ k = 0 ∨ ∃ n, x = Vertex.mk n k) → k ≤ th.previousRound g v) ∧
      ((∀ (x x_1 : ℕ), (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) → x < x_1 →
        ∀ (x_2 : Vertex node), th.vertexMem x_2 (th.subdagVertices g v) = true →
          (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
          (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
          ∃ x_3 x_4, (v = Vertex.genesis ∧ x_4 = 0 ∨ ∃ n, v = Vertex.mk n x_4) ∧ x_3 < x_4 ∧
            ∃ x_5, th.vertexMem x_5 (th.subdagVertices g v) = true ∧
              (x_5 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_5 = Vertex.mk (th.leader r) r) ∧
              (x_5 = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, x_5 = Vertex.mk n x_3) ∧ x < x_3) →
        th.previousRound g v = th.emptyMaximum))
    (g g' : dagStore) (v : Vertex node)
    (hsub : th.subdagVertices g' v = th.subdagVertices g v) :
    th.previousRound g' v = th.previousRound g v := by
  obtain ⟨A1, A2⟩ := h_previous_round g v
  obtain ⟨B1, B2⟩ := h_previous_round g' v
  rw [hsub] at B1 B2
  by_cases hc : ∃ (r b : ℕ), (v = Vertex.genesis ∧ b = 0 ∨ ∃ n, v = Vertex.mk n b) ∧ r < b ∧
      ∃ (y : Vertex node), th.vertexMem y (th.subdagVertices g v) = true ∧
        (y = Vertex.genesis ∨ ∃ r, 0 < r ∧ y = Vertex.mk (th.leader r) r) ∧
        (y = Vertex.genesis ∧ r = 0 ∨ ∃ n, y = Vertex.mk n r) ∧
        (∀ (k x_3 : ℕ), (v = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, v = Vertex.mk n x_3) → k < x_3 →
          ∀ (x_4 : Vertex node), th.vertexMem x_4 (th.subdagVertices g v) = true →
            (x_4 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_4 = Vertex.mk (th.leader r) r) →
            (x_4 = Vertex.genesis ∧ k = 0 ∨ ∃ n, x_4 = Vertex.mk n k) → k ≤ r)
  · obtain ⟨r, b, hb, hrb, y, hy1, hy2, hy3, hmax⟩ := hc
    obtain ⟨⟨b1, hb1, hlt1, y1, hm1, hl1, hr1⟩, hmax1⟩ := A1 r b hb hrb y hy1 hy2 hy3 hmax
    obtain ⟨⟨b2, hb2, hlt2, y2, hm2, hl2, hr2⟩, hmax2⟩ := B1 r b hb hrb y hy1 hy2 hy3 hmax
    have e1 := hmax1 _ b2 hb2 hlt2 y2 hm2 hl2 hr2
    have e2 := hmax2 _ b1 hb1 hlt1 y1 hm1 hl1 hr1
    omega
  · have hno : ∀ (x x_1 : ℕ), (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) → x < x_1 →
        ∀ (x_2 : Vertex node), th.vertexMem x_2 (th.subdagVertices g v) = true →
          (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
          (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
          ∃ x_3 x_4, (v = Vertex.genesis ∧ x_4 = 0 ∨ ∃ n, v = Vertex.mk n x_4) ∧ x_3 < x_4 ∧
            ∃ x_5, th.vertexMem x_5 (th.subdagVertices g v) = true ∧
              (x_5 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_5 = Vertex.mk (th.leader r) r) ∧
              (x_5 = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, x_5 = Vertex.mk n x_3) ∧ x < x_3 := by
      intro x x1 hx1 hlt x2 hm hl hr
      by_contra hne
      apply hc
      refine ⟨x, x1, hx1, hlt, x2, hm, hl, hr, ?_⟩
      intro k x3 hx3 hk x4 hm4 hl4 hr4
      by_contra hgt
      exact hne ⟨k, x3, hx3, hk, x4, hm4, hl4, hr4, by omega⟩
    rw [A2 hno, B2 hno]

theorem sf_subdag_eq {node : Type} [DecidableEq node] {dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_NodeIndexBounded : ∀ (n : node), th.nodeIndex n < th.nodeCount)
    (h_NodeIndexInjective : ∀ (n m : node), th.nodeIndex n = th.nodeIndex m → n = m)
    (h_vertex_set_ext : ∀ (s t : vertexSet), (∀ (x : Vertex node), th.vertexMem x s = th.vertexMem x t) → s = t)
    (h_vertex_empty : ∀ (x : Vertex node), th.vertexMem x th.emptyVertices = false)
    (h_vertex_insert : ∀ (s : vertexSet) (x y : Vertex node),
        th.vertexMem x (th.insertVertex s y) = true ↔ th.vertexMem x s = true ∨ x = y)
    (h_subdag_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = false →
        (th.vertexMem x (th.subdagVertices g v) = true ↔
          ∀ (s : vertexSet), th.vertexMem v s = true →
            (∀ (p q : Vertex node), th.vertexMem p s = true →
              (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) →
              (p = Vertex.genesis ∧ (q = Vertex.genesis ∧ th.genesisLoop g = true ∨
                  ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
                ∃ n r, p = Vertex.mk n r ∧ (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                  ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)) →
              th.vertexMem q s = true) →
            th.vertexMem x s = true))
    (h_descendant_domain : ∀ (g : dagStore) (v x : Vertex node), th.useDescendantEquations g = true →
      (th.vertexMem x (th.descendantDomain g v) = true ↔
        (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∨ x = v))
    (h_descendant_children : ∀ (g : dagStore) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.childrenOfSet g s) = true ↔
          ∃ p, th.vertexMem p s = true ∧
            (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
            (p = Vertex.genesis ∧ (x = Vertex.genesis ∧ th.genesisLoop g = true ∨
                ∃ m k, x = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
              ∃ n r, p = Vertex.mk n r ∧ (x = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                ∃ m k, x = Vertex.mk m k ∧ th.hasEdge g n r m k = true))))
    (h_descendant_equation : ∀ (g : dagStore) (v : Vertex node) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
      (∀ (p : Vertex node), th.vertexMem p s = true → th.vertexMem p (th.descendantDomain g v) = true) →
      (th.vertexMem x (th.descendants g (th.descendantDomain g v) s) = true ↔
        (∃ p, th.vertexMem p s = true) ∧
          (th.vertexMem x (th.childrenOfSet g s) = true ∨
           th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.childrenOfSet g s)) = true)))
    (h_descendant_read : ∀ (g : dagStore) (v x : Vertex node), th.useDescendantEquations g = true →
      (th.vertexMem x (th.subdagVertices g v) = true ↔
        x = v ∨ th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.insertVertex th.emptyVertices v)) = true))
    (g g' : dagStore) (B B' : Nat)
    (w_gen : th.hasGenesis g = true)
    (w_loop : th.genesisLoop g = false)
    (w_fg : ∀ (n : node) (r : Nat), th.fromGenesis g n r = false)
    (w_gev : ∀ (n : node) (r : Nat), th.hasGenesisEdge g n r = true → th.hasVertex g n r = true)
    (w_ger : ∀ (n : node) (r : Nat), th.hasGenesisEdge g n r = true → r = 1)
    (w_es : ∀ (n m : node) (r k : Nat), th.hasEdge g n r m k = true → th.hasVertex g n r = true)
    (w_ed : ∀ (n m : node) (r k : Nat), th.hasEdge g n r m k = true → th.hasVertex g m k = true)
    (w_er : ∀ (n m : node) (r k : Nat), th.hasEdge g n r m k = true → k + 1 = r)
    (w_b : ∀ (n : node) (r : Nat), th.hasVertex g n r = true → r ≤ B)
    (w_gen' : th.hasGenesis g' = true)
    (w_loop' : th.genesisLoop g' = false)
    (w_fg' : ∀ (n : node) (r : Nat), th.fromGenesis g' n r = false)
    (w_gev' : ∀ (n : node) (r : Nat), th.hasGenesisEdge g' n r = true → th.hasVertex g' n r = true)
    (w_ger' : ∀ (n : node) (r : Nat), th.hasGenesisEdge g' n r = true → r = 1)
    (w_es' : ∀ (n m : node) (r k : Nat), th.hasEdge g' n r m k = true → th.hasVertex g' n r = true)
    (w_ed' : ∀ (n m : node) (r k : Nat), th.hasEdge g' n r m k = true → th.hasVertex g' m k = true)
    (w_er' : ∀ (n m : node) (r k : Nat), th.hasEdge g' n r m k = true → k + 1 = r)
    (w_b' : ∀ (n : node) (r : Nat), th.hasVertex g' n r = true → r ≤ B')
    (hsame : ∀ (n : node) (r : Nat), th.hasVertex g n r = true →
       th.hasGenesisEdge g' n r = th.hasGenesisEdge g n r ∧
       ∀ (m : node) (k : Nat), th.hasEdge g' n r m k = th.hasEdge g n r m k)
    (w : Vertex node)
    (hw : w = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, w = Vertex.mk n r ∧ th.hasVertex g n r = true) :
    th.subdagVertices g' w = th.subdagVertices g w := by
  apply h_vertex_set_ext
  intro x
  rw [Bool.eq_iff_iff,
    sf_subdag_iff th h_NodeIndexBounded h_NodeIndexInjective h_vertex_empty h_vertex_insert h_subdag_vertices
      h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read g' B'
      w_gen' w_loop' w_fg' w_gev' w_ger' w_es' w_ed' w_er' w_b',
    sf_subdag_iff th h_NodeIndexBounded h_NodeIndexInjective h_vertex_empty h_vertex_insert h_subdag_vertices
      h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read g B
      w_gen w_loop w_fg w_gev w_ger w_es w_ed w_er w_b]
  refine sf_rtg_congr _ _
    (fun p => p = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, p = Vertex.mk n r ∧ th.hasVertex g n r = true)
    ?_ ?_ w hw x
  · rintro p q _ ⟨n, r, _, ⟨rfl, _⟩ | ⟨m, k, rfl, he⟩⟩
    · exact Or.inl ⟨rfl, w_gen⟩
    · exact Or.inr ⟨m, k, rfl, w_ed _ _ _ _ he⟩
  · intro p q hp
    rcases hp with ⟨rfl, _⟩ | ⟨n0, r0, rfl, hv⟩
    · constructor
      · rintro ⟨n, r, h, _⟩
        cases h
      · rintro ⟨n, r, h, _⟩
        cases h
    · obtain ⟨hge, he⟩ := hsame n0 r0 hv
      constructor
      · rintro ⟨n, r, h, h'⟩
        cases h
        refine ⟨n0, r0, rfl, ?_⟩
        simpa only [hge, he] using h'
      · rintro ⟨n, r, h, h'⟩
        cases h
        refine ⟨n0, r0, rfl, ?_⟩
        simpa only [hge, he] using h'

theorem sf_linear_mono {node : Type} [DecidableEq node] {dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_vertex_set_ext : ∀ (s t : vertexSet), (∀ (x : Vertex node), th.vertexMem x s = th.vertexMem x t) → s = t)
    (h_previous_round : ∀ (g : dagStore) (v : Vertex node),
      (∀ (x x_1 : ℕ), (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) → x < x_1 →
        ∀ (x_2 : Vertex node), th.vertexMem x_2 (th.subdagVertices g v) = true →
          (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
          (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
          (∀ (k x_3 : ℕ), (v = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, v = Vertex.mk n x_3) → k < x_3 →
            ∀ (x_4 : Vertex node), th.vertexMem x_4 (th.subdagVertices g v) = true →
              (x_4 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_4 = Vertex.mk (th.leader r) r) →
              (x_4 = Vertex.genesis ∧ k = 0 ∨ ∃ n, x_4 = Vertex.mk n k) → k ≤ x) →
          (∃ bound, (v = Vertex.genesis ∧ bound = 0 ∨ ∃ n, v = Vertex.mk n bound) ∧ th.previousRound g v < bound ∧
            ∃ x, th.vertexMem x (th.subdagVertices g v) = true ∧
              (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
              (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨ ∃ n, x = Vertex.mk n (th.previousRound g v))) ∧
          ∀ (k x : ℕ), (v = Vertex.genesis ∧ x = 0 ∨ ∃ n, v = Vertex.mk n x) → k < x →
            ∀ (x : Vertex node), th.vertexMem x (th.subdagVertices g v) = true →
              (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) →
              (x = Vertex.genesis ∧ k = 0 ∨ ∃ n, x = Vertex.mk n k) → k ≤ th.previousRound g v) ∧
      ((∀ (x x_1 : ℕ), (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) → x < x_1 →
        ∀ (x_2 : Vertex node), th.vertexMem x_2 (th.subdagVertices g v) = true →
          (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
          (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
          ∃ x_3 x_4, (v = Vertex.genesis ∧ x_4 = 0 ∨ ∃ n, v = Vertex.mk n x_4) ∧ x_3 < x_4 ∧
            ∃ x_5, th.vertexMem x_5 (th.subdagVertices g v) = true ∧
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
          th.vertexMem x (th.subdagVertices g (th.chooseVertex (th.previousCandidates g v))) = false ∧
            ¬x = v)
    (h_linear_graph : ∀ (g : dagStore) (v : Vertex node) (q : List (Vertex node)),
      th.linearGraph g v q = true ↔
        (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
          (v = Vertex.genesis ∧ q = [] ∨
            ¬v = Vertex.genesis ∧
              ∃ earlierLog, th.linearGraph g (th.chooseVertex (th.previousCandidates g v)) earlierLog = true ∧
                ∃ x, th.orderGraph (th.remainingVertices g v) x = true ∧
                  q = Append.append (Append.append earlierLog x) [v]))
    (g g' : dagStore)
    (hdv : ∀ w : Vertex node,
       (w = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, w = Vertex.mk n r ∧ th.hasVertex g n r = true) →
       (w = Vertex.genesis ∧ th.hasGenesis g' = true ∨ ∃ n r, w = Vertex.mk n r ∧ th.hasVertex g' n r = true))
    (hsub : ∀ w : Vertex node,
       (w = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, w = Vertex.mk n r ∧ th.hasVertex g n r = true) →
       th.subdagVertices g' w = th.subdagVertices g w) :
    ∀ (v : Vertex node) (q : List (Vertex node)), th.linearGraph g v q = true → th.linearGraph g' v q = true := by
  suffices H : ∀ (N : Nat) (v : Vertex node) (q : List (Vertex node)), q.length < N →
      th.linearGraph g v q = true → th.linearGraph g' v q = true from
    fun v q => H (q.length + 1) v q (Nat.lt_succ_self _)
  intro N
  induction N with
  | zero => intro v q hq; omega
  | succ N ih =>
    intro v q hq hL
    rw [h_linear_graph] at hL
    rw [h_linear_graph]
    obtain ⟨hv, hcase⟩ := hL
    refine ⟨hdv v hv, ?_⟩
    rcases hcase with ⟨h1, h2⟩ | ⟨hne, eL, hEL, mid, hO, rfl⟩
    · exact Or.inl ⟨h1, h2⟩
    · have hpv := ((h_linear_graph g _ eL).mp hEL).1
      have hs1 := hsub v hv
      have hs2 := hsub _ hpv
      have hpr : th.previousRound g' v = th.previousRound g v :=
        sf_prev_round_congr th h_previous_round g g' v hs1
      have hpc : th.previousCandidates g' v = th.previousCandidates g v := by
        apply h_vertex_set_ext; intro x
        rw [Bool.eq_iff_iff, h_previous_candidates, h_previous_candidates, hs1, hpr]
      have hrem : th.remainingVertices g' v = th.remainingVertices g v := by
        apply h_vertex_set_ext; intro x
        rw [Bool.eq_iff_iff, h_remaining_vertices, h_remaining_vertices, hpc, hs1, hs2]
      have hlen : eL.length < N := by
        have h3 : (eL ++ mid ++ [v]).length < N + 1 := hq
        simp only [List.length_append, List.length_singleton] at h3
        omega
      refine Or.inr ⟨hne, eL, ?_, mid, ?_, rfl⟩
      · rw [hpc]
        exact ih _ _ hlen hEL
      · rw [hrem]
        exact hO
end

-- lemma module sf_lin_stable
section
theorem sf_lin_stable_advance {node : Type} [DecidableEq node] {dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_NodeIndexBounded : ∀ (n : node), th.nodeIndex n < th.nodeCount)
    (h_NodeIndexInjective : ∀ (n m : node), th.nodeIndex n = th.nodeIndex m → n = m)
    (h_vertex_set_ext : ∀ (s t : vertexSet), (∀ (x : Vertex node), th.vertexMem x s = th.vertexMem x t) → s = t)
    (h_vertex_empty : ∀ (x : Vertex node), th.vertexMem x th.emptyVertices = false)
    (h_vertex_insert : ∀ (s : vertexSet) (x y : Vertex node),
        th.vertexMem x (th.insertVertex s y) = true ↔ th.vertexMem x s = true ∨ x = y)
    (h_subdag_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = false →
        (th.vertexMem x (th.subdagVertices g v) = true ↔
          ∀ (s : vertexSet), th.vertexMem v s = true →
            (∀ (p q : Vertex node), th.vertexMem p s = true →
              (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) →
              (p = Vertex.genesis ∧ (q = Vertex.genesis ∧ th.genesisLoop g = true ∨
                  ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
                ∃ n r, p = Vertex.mk n r ∧ (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                  ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)) →
              th.vertexMem q s = true) →
            th.vertexMem x s = true))
    (h_descendant_domain : ∀ (g : dagStore) (v x : Vertex node), th.useDescendantEquations g = true →
      (th.vertexMem x (th.descendantDomain g v) = true ↔
        (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∨ x = v))
    (h_descendant_children : ∀ (g : dagStore) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.childrenOfSet g s) = true ↔
          ∃ p, th.vertexMem p s = true ∧
            (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
            (p = Vertex.genesis ∧ (x = Vertex.genesis ∧ th.genesisLoop g = true ∨
                ∃ m k, x = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
              ∃ n r, p = Vertex.mk n r ∧ (x = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                ∃ m k, x = Vertex.mk m k ∧ th.hasEdge g n r m k = true))))
    (h_descendant_equation : ∀ (g : dagStore) (v : Vertex node) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
      (∀ (p : Vertex node), th.vertexMem p s = true → th.vertexMem p (th.descendantDomain g v) = true) →
      (th.vertexMem x (th.descendants g (th.descendantDomain g v) s) = true ↔
        (∃ p, th.vertexMem p s = true) ∧
          (th.vertexMem x (th.childrenOfSet g s) = true ∨
           th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.childrenOfSet g s)) = true)))
    (h_descendant_read : ∀ (g : dagStore) (v x : Vertex node), th.useDescendantEquations g = true →
      (th.vertexMem x (th.subdagVertices g v) = true ↔
        x = v ∨ th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.insertVertex th.emptyVertices v)) = true))
    (h_previous_round : ∀ (g : dagStore) (v : Vertex node),
      (∀ (x x_1 : ℕ), (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) → x < x_1 →
        ∀ (x_2 : Vertex node), th.vertexMem x_2 (th.subdagVertices g v) = true →
          (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
          (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
          (∀ (k x_3 : ℕ), (v = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, v = Vertex.mk n x_3) → k < x_3 →
            ∀ (x_4 : Vertex node), th.vertexMem x_4 (th.subdagVertices g v) = true →
              (x_4 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_4 = Vertex.mk (th.leader r) r) →
              (x_4 = Vertex.genesis ∧ k = 0 ∨ ∃ n, x_4 = Vertex.mk n k) → k ≤ x) →
          (∃ bound, (v = Vertex.genesis ∧ bound = 0 ∨ ∃ n, v = Vertex.mk n bound) ∧ th.previousRound g v < bound ∧
            ∃ x, th.vertexMem x (th.subdagVertices g v) = true ∧
              (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
              (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨ ∃ n, x = Vertex.mk n (th.previousRound g v))) ∧
          ∀ (k x : ℕ), (v = Vertex.genesis ∧ x = 0 ∨ ∃ n, v = Vertex.mk n x) → k < x →
            ∀ (x : Vertex node), th.vertexMem x (th.subdagVertices g v) = true →
              (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) →
              (x = Vertex.genesis ∧ k = 0 ∨ ∃ n, x = Vertex.mk n k) → k ≤ th.previousRound g v) ∧
      ((∀ (x x_1 : ℕ), (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) → x < x_1 →
        ∀ (x_2 : Vertex node), th.vertexMem x_2 (th.subdagVertices g v) = true →
          (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
          (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
          ∃ x_3 x_4, (v = Vertex.genesis ∧ x_4 = 0 ∨ ∃ n, v = Vertex.mk n x_4) ∧ x_3 < x_4 ∧
            ∃ x_5, th.vertexMem x_5 (th.subdagVertices g v) = true ∧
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
          th.vertexMem x (th.subdagVertices g (th.chooseVertex (th.previousCandidates g v))) = false ∧
            ¬x = v)
    (h_linear_graph : ∀ (g : dagStore) (v : Vertex node) (q : List (Vertex node)),
      th.linearGraph g v q = true ↔
        (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
          (v = Vertex.genesis ∧ q = [] ∨
            ¬v = Vertex.genesis ∧
              ∃ earlierLog, th.linearGraph g (th.chooseVertex (th.previousCandidates g v)) earlierLog = true ∧
                ∃ x, th.orderGraph (th.remainingVertices g v) x = true ∧
                  q = Append.append (Append.append earlierLog x) [v]))
    (h_dag_advance_genesis : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ),
      th.hasGenesis (th.advanceDag g self r d) = th.hasGenesis g)
    (h_dag_advance_vertex : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ) (n : node) (k : ℕ),
      th.hasVertex (th.advanceDag g self r d) n k = true ↔ th.hasVertex g n k = true ∨ n = self ∧ k = r)
    (h_dag_advance_genesis_edges : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ) (n : node) (k : ℕ),
      th.hasGenesisEdge (th.advanceDag g self r d) n k = th.hasGenesisEdge g n k)
    (h_dag_advance_edge : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ) (n : node) (i : ℕ)
      (m : node) (j : ℕ), th.hasEdge (th.advanceDag g self r d) n i m j = true ↔
        th.hasEdge g n i m j = true ∨ n = self ∧ i = r ∧ j = r - 1 ∧ m ∈ d)
    (h_dag_advance_from_genesis : ∀ (d : Finset node) (g : dagStore) (self : node) (r : ℕ),
      (∀ (n : node) (k : ℕ), th.fromGenesis (th.advanceDag g self r d) n k = th.fromGenesis g n k) ∧
        th.genesisLoop (th.advanceDag g self r d) = th.genesisLoop g)
    (g : dagStore) (B : Nat)
    (w_gen : th.hasGenesis g = true)
    (w_loop : th.genesisLoop g = false)
    (w_fg : ∀ (n : node) (r : Nat), th.fromGenesis g n r = false)
    (w_gev : ∀ (n : node) (r : Nat), th.hasGenesisEdge g n r = true → th.hasVertex g n r = true)
    (w_ger : ∀ (n : node) (r : Nat), th.hasGenesisEdge g n r = true → r = 1)
    (w_es : ∀ (n m : node) (r k : Nat), th.hasEdge g n r m k = true → th.hasVertex g n r = true)
    (w_ed : ∀ (n m : node) (r k : Nat), th.hasEdge g n r m k = true → th.hasVertex g m k = true)
    (w_er : ∀ (n m : node) (r k : Nat), th.hasEdge g n r m k = true → k + 1 = r)
    (w_b : ∀ (n : node) (r : Nat), th.hasVertex g n r = true → r ≤ B)
    (s : node) (r : Nat) (d : Finset node)
    (hfresh : th.hasVertex g s r = false) (h2 : 2 ≤ r)
    (hd : ∀ m ∈ d, th.hasVertex g m (r - 1) = true)
    (v : Vertex node) (q : List (Vertex node))
    (hL : th.linearGraph g v q = true) :
    th.linearGraph (th.advanceDag g s r d) v q = true := by
  have e_gen := h_dag_advance_genesis d g s r
  have e_v := h_dag_advance_vertex d g s r
  have e_ge := h_dag_advance_genesis_edges d g s r
  have e_e := h_dag_advance_edge d g s r
  obtain ⟨e_fg, e_loop⟩ := h_dag_advance_from_genesis d g s r
  have w_gen' : th.hasGenesis (th.advanceDag g s r d) = true := by rw [e_gen]; exact w_gen
  have w_loop' : th.genesisLoop (th.advanceDag g s r d) = false := by rw [e_loop]; exact w_loop
  have w_fg' : ∀ (n : node) (k : Nat), th.fromGenesis (th.advanceDag g s r d) n k = false :=
    fun n k => by rw [e_fg]; exact w_fg n k
  have w_gev' : ∀ (n : node) (k : Nat), th.hasGenesisEdge (th.advanceDag g s r d) n k = true →
      th.hasVertex (th.advanceDag g s r d) n k = true :=
    fun n k h => (e_v n k).mpr (Or.inl (w_gev n k (by rw [e_ge] at h; exact h)))
  have w_ger' : ∀ (n : node) (k : Nat), th.hasGenesisEdge (th.advanceDag g s r d) n k = true → k = 1 :=
    fun n k h => w_ger n k (by rw [e_ge] at h; exact h)
  have w_es' : ∀ (n m : node) (i j : Nat), th.hasEdge (th.advanceDag g s r d) n i m j = true →
      th.hasVertex (th.advanceDag g s r d) n i = true := by
    intro n m i j h
    rcases (e_e n i m j).mp h with h | ⟨hn, hi, _, _⟩
    · exact (e_v _ _).mpr (Or.inl (w_es _ _ _ _ h))
    · exact (e_v _ _).mpr (Or.inr ⟨hn, hi⟩)
  have w_ed' : ∀ (n m : node) (i j : Nat), th.hasEdge (th.advanceDag g s r d) n i m j = true →
      th.hasVertex (th.advanceDag g s r d) m j = true := by
    intro n m i j h
    rcases (e_e n i m j).mp h with h | ⟨_, _, hj, hm⟩
    · exact (e_v _ _).mpr (Or.inl (w_ed _ _ _ _ h))
    · rw [hj]; exact (e_v _ _).mpr (Or.inl (hd m hm))
  have w_er' : ∀ (n m : node) (i j : Nat), th.hasEdge (th.advanceDag g s r d) n i m j = true → j + 1 = i := by
    intro n m i j h
    rcases (e_e n i m j).mp h with h | ⟨_, hi, hj, _⟩
    · exact w_er _ _ _ _ h
    · omega
  have w_b' : ∀ (n : node) (k : Nat), th.hasVertex (th.advanceDag g s r d) n k = true → k ≤ max B r := by
    intro n k h
    rcases (e_v n k).mp h with h | ⟨_, hk⟩
    · exact le_max_of_le_left (w_b n k h)
    · rw [hk]; exact le_max_right _ _
  have hsame : ∀ (n : node) (k : Nat), th.hasVertex g n k = true →
      th.hasGenesisEdge (th.advanceDag g s r d) n k = th.hasGenesisEdge g n k ∧
      ∀ (m : node) (j : Nat), th.hasEdge (th.advanceDag g s r d) n k m j = th.hasEdge g n k m j := by
    intro n k hv
    refine ⟨e_ge n k, fun m j => ?_⟩
    rw [Bool.eq_iff_iff, e_e]
    constructor
    · rintro (h | ⟨hn, hk, _, _⟩)
      · exact h
      · rw [hn, hk, hfresh] at hv; cases hv
    · exact Or.inl
  have hdv : ∀ w : Vertex node,
      (w = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n k, w = Vertex.mk n k ∧ th.hasVertex g n k = true) →
      (w = Vertex.genesis ∧ th.hasGenesis (th.advanceDag g s r d) = true ∨
        ∃ n k, w = Vertex.mk n k ∧ th.hasVertex (th.advanceDag g s r d) n k = true) := by
    rintro w (⟨rfl, _⟩ | ⟨n, k, rfl, h⟩)
    · exact Or.inl ⟨rfl, w_gen'⟩
    · exact Or.inr ⟨n, k, rfl, (e_v n k).mpr (Or.inl h)⟩
  exact sf_linear_mono th h_vertex_set_ext h_previous_round h_previous_candidates h_remaining_vertices
    h_linear_graph g _ hdv
    (fun w hw => sf_subdag_eq th h_NodeIndexBounded h_NodeIndexInjective h_vertex_set_ext h_vertex_empty
      h_vertex_insert h_subdag_vertices h_descendant_domain h_descendant_children h_descendant_equation
      h_descendant_read g _ B (max B r) w_gen w_loop w_fg w_gev w_ger w_es w_ed w_er w_b
      w_gen' w_loop' w_fg' w_gev' w_ger' w_es' w_ed' w_er' w_b' hsame w hw) v q hL

theorem sf_lin_stable_start {node : Type} [DecidableEq node] {dagStore vertexSet linearTable : Type}
    (th : Theory node (Finset node) dagStore vertexSet linearTable)
    (h_NodeIndexBounded : ∀ (n : node), th.nodeIndex n < th.nodeCount)
    (h_NodeIndexInjective : ∀ (n m : node), th.nodeIndex n = th.nodeIndex m → n = m)
    (h_vertex_set_ext : ∀ (s t : vertexSet), (∀ (x : Vertex node), th.vertexMem x s = th.vertexMem x t) → s = t)
    (h_vertex_empty : ∀ (x : Vertex node), th.vertexMem x th.emptyVertices = false)
    (h_vertex_insert : ∀ (s : vertexSet) (x y : Vertex node),
        th.vertexMem x (th.insertVertex s y) = true ↔ th.vertexMem x s = true ∨ x = y)
    (h_subdag_vertices : ∀ (g : dagStore) (v x : Vertex node),
      th.useDescendantEquations g = false →
        (th.vertexMem x (th.subdagVertices g v) = true ↔
          ∀ (s : vertexSet), th.vertexMem v s = true →
            (∀ (p q : Vertex node), th.vertexMem p s = true →
              (q = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, q = Vertex.mk n r ∧ th.hasVertex g n r = true) →
              (p = Vertex.genesis ∧ (q = Vertex.genesis ∧ th.genesisLoop g = true ∨
                  ∃ m k, q = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
                ∃ n r, p = Vertex.mk n r ∧ (q = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                  ∃ m k, q = Vertex.mk m k ∧ th.hasEdge g n r m k = true)) →
              th.vertexMem q s = true) →
            th.vertexMem x s = true))
    (h_descendant_domain : ∀ (g : dagStore) (v x : Vertex node), th.useDescendantEquations g = true →
      (th.vertexMem x (th.descendantDomain g v) = true ↔
        (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∨ x = v))
    (h_descendant_children : ∀ (g : dagStore) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
        (th.vertexMem x (th.childrenOfSet g s) = true ↔
          ∃ p, th.vertexMem p s = true ∧
            (x = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, x = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
            (p = Vertex.genesis ∧ (x = Vertex.genesis ∧ th.genesisLoop g = true ∨
                ∃ m k, x = Vertex.mk m k ∧ th.fromGenesis g m k = true) ∨
              ∃ n r, p = Vertex.mk n r ∧ (x = Vertex.genesis ∧ th.hasGenesisEdge g n r = true ∨
                ∃ m k, x = Vertex.mk m k ∧ th.hasEdge g n r m k = true))))
    (h_descendant_equation : ∀ (g : dagStore) (v : Vertex node) (s : vertexSet) (x : Vertex node),
      th.useDescendantEquations g = true →
      (∀ (p : Vertex node), th.vertexMem p s = true → th.vertexMem p (th.descendantDomain g v) = true) →
      (th.vertexMem x (th.descendants g (th.descendantDomain g v) s) = true ↔
        (∃ p, th.vertexMem p s = true) ∧
          (th.vertexMem x (th.childrenOfSet g s) = true ∨
           th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.childrenOfSet g s)) = true)))
    (h_descendant_read : ∀ (g : dagStore) (v x : Vertex node), th.useDescendantEquations g = true →
      (th.vertexMem x (th.subdagVertices g v) = true ↔
        x = v ∨ th.vertexMem x (th.descendants g (th.descendantDomain g v) (th.insertVertex th.emptyVertices v)) = true))
    (h_previous_round : ∀ (g : dagStore) (v : Vertex node),
      (∀ (x x_1 : ℕ), (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) → x < x_1 →
        ∀ (x_2 : Vertex node), th.vertexMem x_2 (th.subdagVertices g v) = true →
          (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
          (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
          (∀ (k x_3 : ℕ), (v = Vertex.genesis ∧ x_3 = 0 ∨ ∃ n, v = Vertex.mk n x_3) → k < x_3 →
            ∀ (x_4 : Vertex node), th.vertexMem x_4 (th.subdagVertices g v) = true →
              (x_4 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_4 = Vertex.mk (th.leader r) r) →
              (x_4 = Vertex.genesis ∧ k = 0 ∨ ∃ n, x_4 = Vertex.mk n k) → k ≤ x) →
          (∃ bound, (v = Vertex.genesis ∧ bound = 0 ∨ ∃ n, v = Vertex.mk n bound) ∧ th.previousRound g v < bound ∧
            ∃ x, th.vertexMem x (th.subdagVertices g v) = true ∧
              (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) ∧
              (x = Vertex.genesis ∧ th.previousRound g v = 0 ∨ ∃ n, x = Vertex.mk n (th.previousRound g v))) ∧
          ∀ (k x : ℕ), (v = Vertex.genesis ∧ x = 0 ∨ ∃ n, v = Vertex.mk n x) → k < x →
            ∀ (x : Vertex node), th.vertexMem x (th.subdagVertices g v) = true →
              (x = Vertex.genesis ∨ ∃ r, 0 < r ∧ x = Vertex.mk (th.leader r) r) →
              (x = Vertex.genesis ∧ k = 0 ∨ ∃ n, x = Vertex.mk n k) → k ≤ th.previousRound g v) ∧
      ((∀ (x x_1 : ℕ), (v = Vertex.genesis ∧ x_1 = 0 ∨ ∃ n, v = Vertex.mk n x_1) → x < x_1 →
        ∀ (x_2 : Vertex node), th.vertexMem x_2 (th.subdagVertices g v) = true →
          (x_2 = Vertex.genesis ∨ ∃ r, 0 < r ∧ x_2 = Vertex.mk (th.leader r) r) →
          (x_2 = Vertex.genesis ∧ x = 0 ∨ ∃ n, x_2 = Vertex.mk n x) →
          ∃ x_3 x_4, (v = Vertex.genesis ∧ x_4 = 0 ∨ ∃ n, v = Vertex.mk n x_4) ∧ x_3 < x_4 ∧
            ∃ x_5, th.vertexMem x_5 (th.subdagVertices g v) = true ∧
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
          th.vertexMem x (th.subdagVertices g (th.chooseVertex (th.previousCandidates g v))) = false ∧
            ¬x = v)
    (h_linear_graph : ∀ (g : dagStore) (v : Vertex node) (q : List (Vertex node)),
      th.linearGraph g v q = true ↔
        (v = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n r, v = Vertex.mk n r ∧ th.hasVertex g n r = true) ∧
          (v = Vertex.genesis ∧ q = [] ∨
            ¬v = Vertex.genesis ∧
              ∃ earlierLog, th.linearGraph g (th.chooseVertex (th.previousCandidates g v)) earlierLog = true ∧
                ∃ x, th.orderGraph (th.remainingVertices g v) x = true ∧
                  q = Append.append (Append.append earlierLog x) [v]))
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
    (g : dagStore) (B : Nat)
    (w_gen : th.hasGenesis g = true)
    (w_loop : th.genesisLoop g = false)
    (w_fg : ∀ (n : node) (r : Nat), th.fromGenesis g n r = false)
    (w_gev : ∀ (n : node) (r : Nat), th.hasGenesisEdge g n r = true → th.hasVertex g n r = true)
    (w_ger : ∀ (n : node) (r : Nat), th.hasGenesisEdge g n r = true → r = 1)
    (w_es : ∀ (n m : node) (r k : Nat), th.hasEdge g n r m k = true → th.hasVertex g n r = true)
    (w_ed : ∀ (n m : node) (r k : Nat), th.hasEdge g n r m k = true → th.hasVertex g m k = true)
    (w_er : ∀ (n m : node) (r k : Nat), th.hasEdge g n r m k = true → k + 1 = r)
    (w_b : ∀ (n : node) (r : Nat), th.hasVertex g n r = true → r ≤ B)
    (s : node) (hfresh : th.hasVertex g s 1 = false)
    (v : Vertex node) (q : List (Vertex node))
    (hL : th.linearGraph g v q = true) :
    th.linearGraph (th.startDag g s) v q = true := by
  have e_gen := h_dag_start_genesis g s
  have e_v := h_dag_start_vertex g s
  have e_ge := h_dag_start_edge g s
  have e_e := h_dag_start_other_edges g s
  obtain ⟨e_fg, e_loop⟩ := h_dag_start_from_genesis g s
  have w_gen' : th.hasGenesis (th.startDag g s) = true := by rw [e_gen]; exact w_gen
  have w_loop' : th.genesisLoop (th.startDag g s) = false := by rw [e_loop]; exact w_loop
  have w_fg' : ∀ (n : node) (k : Nat), th.fromGenesis (th.startDag g s) n k = false :=
    fun n k => by rw [e_fg]; exact w_fg n k
  have w_gev' : ∀ (n : node) (k : Nat), th.hasGenesisEdge (th.startDag g s) n k = true →
      th.hasVertex (th.startDag g s) n k = true := by
    intro n k h
    rcases (e_ge n k).mp h with h | ⟨hn, hk⟩
    · exact (e_v n k).mpr (Or.inl (w_gev n k h))
    · exact (e_v n k).mpr (Or.inr ⟨hn, hk⟩)
  have w_ger' : ∀ (n : node) (k : Nat), th.hasGenesisEdge (th.startDag g s) n k = true → k = 1 := by
    intro n k h
    rcases (e_ge n k).mp h with h | ⟨_, hk⟩
    · exact w_ger n k h
    · exact hk
  have w_es' : ∀ (n m : node) (i j : Nat), th.hasEdge (th.startDag g s) n i m j = true →
      th.hasVertex (th.startDag g s) n i = true := by
    intro n m i j h
    rw [e_e] at h
    exact (e_v _ _).mpr (Or.inl (w_es _ _ _ _ h))
  have w_ed' : ∀ (n m : node) (i j : Nat), th.hasEdge (th.startDag g s) n i m j = true →
      th.hasVertex (th.startDag g s) m j = true := by
    intro n m i j h
    rw [e_e] at h
    exact (e_v _ _).mpr (Or.inl (w_ed _ _ _ _ h))
  have w_er' : ∀ (n m : node) (i j : Nat), th.hasEdge (th.startDag g s) n i m j = true → j + 1 = i := by
    intro n m i j h
    rw [e_e] at h
    exact w_er _ _ _ _ h
  have w_b' : ∀ (n : node) (k : Nat), th.hasVertex (th.startDag g s) n k = true → k ≤ max B 1 := by
    intro n k h
    rcases (e_v n k).mp h with h | ⟨_, hk⟩
    · exact le_max_of_le_left (w_b n k h)
    · rw [hk]; exact le_max_right _ _
  have hsame : ∀ (n : node) (k : Nat), th.hasVertex g n k = true →
      th.hasGenesisEdge (th.startDag g s) n k = th.hasGenesisEdge g n k ∧
      ∀ (m : node) (j : Nat), th.hasEdge (th.startDag g s) n k m j = th.hasEdge g n k m j := by
    intro n k hv
    refine ⟨?_, fun m j => e_e n k m j⟩
    rw [Bool.eq_iff_iff, e_ge]
    constructor
    · rintro (h | ⟨hn, hk⟩)
      · exact h
      · rw [hn, hk, hfresh] at hv; cases hv
    · exact Or.inl
  have hdv : ∀ w : Vertex node,
      (w = Vertex.genesis ∧ th.hasGenesis g = true ∨ ∃ n k, w = Vertex.mk n k ∧ th.hasVertex g n k = true) →
      (w = Vertex.genesis ∧ th.hasGenesis (th.startDag g s) = true ∨
        ∃ n k, w = Vertex.mk n k ∧ th.hasVertex (th.startDag g s) n k = true) := by
    rintro w (⟨rfl, _⟩ | ⟨n, k, rfl, h⟩)
    · exact Or.inl ⟨rfl, w_gen'⟩
    · exact Or.inr ⟨n, k, rfl, (e_v n k).mpr (Or.inl h)⟩
  exact sf_linear_mono th h_vertex_set_ext h_previous_round h_previous_candidates h_remaining_vertices
    h_linear_graph g _ hdv
    (fun w hw => sf_subdag_eq th h_NodeIndexBounded h_NodeIndexInjective h_vertex_set_ext h_vertex_empty
      h_vertex_insert h_subdag_vertices h_descendant_domain h_descendant_children h_descendant_equation
      h_descendant_read g _ B (max B 1) w_gen w_loop w_fg w_gev w_ger w_es w_ed w_er w_b
      w_gen' w_loop' w_fg' w_gev' w_ger' w_es' w_ed' w_er' w_b' hsame w hw) v q hL
end

-- Baseline candidate clauses for DagConsensusSailfish (direct route).
-- Notation in comments: V(n,r) = vsNR n r, E(n,r,m,k) = esNN n r m k,
-- G(n,r) = esNG n r, L_k = Vertex.mk (leader k) k.

/-! ### Representation: the shape of the stored graph (TypeOK support) -/

-- TypeOK CTI (initial check): genesis must stay present.
-- components: dag
invariant [gen_present] vsGenesis

-- TypeOK CTI: no action adds an arc out of Genesis.
-- components: dag
invariant [no_from_genesis] ∀ (n : node) (r : Nat), ¬ fromGenesis graph n r

-- components: dag
invariant [no_genesis_loop] ¬ genesisLoop graph

-- TypeOK CTI: vertices have rounds in 1..maxR.
-- components: dag
invariant [vertex_round_pos] ∀ (n : node) (r : Nat), vsNR n r → 1 ≤ r

-- components: dag
invariant [vertex_round_max] ∀ (n : node) (r : Nat), vsNR n r → r ≤ maxR

-- TypeOK CTI: a Genesis edge belongs to a stored round-1 vertex.
-- components: dag
invariant [gedge_vertex] ∀ (n : node) (r : Nat), esNG n r → vsNR n r

-- components: dag
invariant [gedge_round] ∀ (n : node) (r : Nat), esNG n r → r = 1

-- Every round-1 vertex points to Genesis (so every vertex reaches Genesis).
-- components: dag
invariant [round1_gedge] ∀ (n : node), vsNR n 1 → esNG n 1

-- TypeOK CTI: edges join stored vertices of consecutive rounds.
-- components: dag
invariant [edge_src] ∀ (n m : node) (r k : Nat), esNN n r m k → vsNR n r

-- components: dag
invariant [edge_dst] ∀ (n m : node) (r k : Nat), esNN n r m k → vsNR m k

-- components: dag
invariant [edge_round] ∀ (n m : node) (r k : Nat), esNN n r m k → k + 1 = r

derive [TypeOK] from [gen_present, no_from_genesis, no_genesis_loop, vertex_round_pos, gedge_vertex, gedge_round, edge_src, edge_dst, edge_round]

/-! ### Correct nodes' own vertices -/

-- A correct node only stores vertices up to its round (so the vertex an
-- action adds is fresh, and edges of stored vertices never change).
-- components: rounds
invariant [correct_vertex_le_round] ∀ (n : node) (r : Nat),
  ¬ FinSet.mem n byz → vsNR n r → r ≤ roundOf n

/-! ### Protocol argument: quorums of edges -/

-- Every vertex above round 1 points to a quorum of the round below.
-- components: quorum
invariant [children_quorum] ∀ (n : node) (r : Nat), vsNR n r → 2 ≤ r →
  ∃ s : nset, isQuorum s ∧ ∀ m, FinSet.mem m s → esNN n r m (r - 1)

-- Leader rule: a leader vertex points to the previous leader vertex, or a
-- quorum of its round (with itself) did not vote for that leader vertex.
-- components: quorum
invariant [leader_rule] ∀ (r : Nat), 2 ≤ r → vsNR (leader r) r →
  esNN (leader r) r (leader (r - 1)) (r - 1) ∨
  ∃ s : nset, isQuorum s ∧ ∀ m, FinSet.mem m s →
    ((vsNR m r ∧ ¬ esNN m r (leader (r - 1)) (r - 1)) ∨ m = leader r)

-- After GST a correct vertex points to every correct vertex of the round below.
-- components: gst
invariant [gst_correct_edges] ∀ (m p : node) (k : Nat),
  ¬ FinSet.mem m byz → ¬ FinSet.mem p byz → 2 ≤ k → gst ≤ k → vsNR m k →
    esNN m k p (k - 1)

-- Every vertex above round 1 points to some vertex of the round below
-- (so every stored vertex reaches Genesis).
-- components: dag
invariant [children_nonempty] ∀ (n : node) (r : Nat), vsNR n r → 2 ≤ r →
  ∃ m, esNN n r m (r - 1)
derive [children_nonempty] from [children_quorum]

/-! ### Protocol argument: what a commit of L_a forces
Commit(a) := ∃ s, isQuorum s ∧ ∀ m ∈ s, E(m, a+1, leader a, a)
(a quorum of round a+1 vertices votes for L_a; what a correct node checks
before it linearizes L_a, and stable since edges are never removed). -/

-- Agreement CTI: a later leader whose history skips L_a. A commit of L_a and
-- a no-vote quorum for L_a intersect in a correct node, so L_{a+1} points to L_a.
-- components: quorum
invariant [commit_next_leader] ∀ (a : Nat), 1 ≤ a →
  (∃ s : nset, isQuorum s ∧ ∀ m, FinSet.mem m s → esNN m (a + 1) (leader a) a) →
  vsNR (leader (a + 1)) (a + 1) → esNN (leader (a + 1)) (a + 1) (leader a) a
derive [commit_next_leader] from [leader_rule]

-- Every round a+2 vertex points to a voter of a committed L_a (quorum
-- intersection with its own children quorum).
-- components: quorum
invariant [commit_two_above] ∀ (a : Nat) (n : node), 1 ≤ a →
  (∃ s : nset, isQuorum s ∧ ∀ m, FinSet.mem m s → esNN m (a + 1) (leader a) a) →
  vsNR n (a + 2) → ∃ m, esNN n (a + 2) m (a + 1) ∧ esNN m (a + 1) (leader a) a
derive [commit_two_above] from [children_quorum]

/-! ### Linearization facts about the current graph (hand-proved derivations) -/

-- Linearize(dag, v) of a stored vertex solves the recursive equation
-- (all solutions exist on a finite round-layered graph rooted at Genesis).
-- components: linear
invariant [lin_value] ∀ (n : node) (k : Nat), vsNR n k →
  linearGraph graph (Vertex.mk n k) (linearValue graph (Vertex.mk n k))
derive [lin_value] from [gen_present, no_from_genesis, no_genesis_loop, vertex_round_pos, vertex_round_max, gedge_vertex, gedge_round, round1_gedge, edge_src, edge_dst, edge_round, children_nonempty]

-- Adding a fresh vertex (no edge points to it) keeps every solution.
-- components: linear
invariant [lin_stable_advance] ∀ (v : Vertex node) (q : List (Vertex node)) (s : node) (r : Nat) (d : nset),
  linearGraph graph v q → ¬ vsNR s r → 2 ≤ r → (∀ m, FinSet.mem m d → vsNR m (r - 1)) →
  linearGraph (advanceDag graph s r d) v q
derive [lin_stable_advance] from [gen_present, no_from_genesis, no_genesis_loop, vertex_round_pos, vertex_round_max, gedge_vertex, gedge_round, edge_src, edge_dst, edge_round]

-- components: linear
invariant [lin_stable_start] ∀ (v : Vertex node) (q : List (Vertex node)) (s : node),
  linearGraph graph v q → ¬ vsNR s 1 → linearGraph (startDag graph s) v q
derive [lin_stable_start] from [gen_present, no_from_genesis, no_genesis_loop, vertex_round_pos, vertex_round_max, gedge_vertex, gedge_round, edge_src, edge_dst, edge_round]

-- Chain: the linearization of a committed L_a agrees with that of every
-- later leader vertex on its whole length (L_a is on L_b's prevLeader chain).
-- components: linear
invariant [chain_prefix] ∀ (a b : Nat) (q1 q2 : List (Vertex node)) (i : Nat), 1 ≤ a → a ≤ b →
  (∃ s : nset, isQuorum s ∧ ∀ m, FinSet.mem m s → esNN m (a + 1) (leader a) a) →
  linearGraph graph (Vertex.mk (leader a) a) q1 →
  linearGraph graph (Vertex.mk (leader b) b) q2 →
  i < q1.length → q1[i]? = q2[i]?
derive [chain_prefix] from [gen_present, no_from_genesis, no_genesis_loop, vertex_round_pos, gedge_vertex, gedge_round, edge_src, edge_dst, edge_round, children_nonempty, commit_next_leader, commit_two_above]

-- components: linear
invariant [chain_mem] ∀ (a b : Nat) (q : List (Vertex node)), 1 ≤ a → a ≤ b →
  (∃ s : nset, isQuorum s ∧ ∀ m, FinSet.mem m s → esNN m (a + 1) (leader a) a) →
  linearGraph graph (Vertex.mk (leader b) b) q →
  ∃ i : Nat, q[i]? = some (Vertex.mk (leader a) a)
derive [chain_mem] from [gen_present, no_from_genesis, no_genesis_loop, vertex_round_pos, gedge_vertex, gedge_round, edge_src, edge_dst, edge_round, children_nonempty, commit_next_leader, commit_two_above]

/-! ### Logs of correct nodes -/

-- Agreement CTI (logs arbitrary): a correct node's log is empty or the
-- linearization (in the current graph) of a committed leader vertex.
-- components: log
invariant [log_shape] ∀ (n : node), ¬ FinSet.mem n byz →
  logOf n = [] ∨ ∃ k : Nat, 1 ≤ k ∧
    (∃ s : nset, isQuorum s ∧ ∀ m, FinSet.mem m s → esNN m (k + 1) (leader k) k) ∧
    linearGraph graph (Vertex.mk (leader k) k) (logOf n)

derive [Agreement] from [log_shape, chain_prefix]

-- Liveness CTI: after GST a correct node passes every round, so when it
-- reached round r+2 all correct round r+1 vertices voted for a correct L_r.
-- components: gst
invariant [live_commit] ∀ (n : node) (r : Nat), ¬ FinSet.mem n byz → 1 ≤ r → gst ≤ r →
  ¬ FinSet.mem (leader r) byz → r + 2 ≤ roundOf n →
  ∃ s : nset, isQuorum s ∧ ∀ m, FinSet.mem m s → esNN m (r + 1) (leader r) r

-- ... and it then linearized L_r or a later leader vertex.
-- components: log, gst
invariant [live_round] ∀ (n : node) (r : Nat), ¬ FinSet.mem n byz → 1 ≤ r → gst ≤ r →
  ¬ FinSet.mem (leader r) byz → r + 2 ≤ roundOf n →
  ∃ k : Nat, r ≤ k ∧ linearGraph graph (Vertex.mk (leader k) k) (logOf n)

derive [Liveness] from [live_round, live_commit, chain_mem]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem chain_prefix_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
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
        (@gen_present ρ σ node node_dec_eq node_inhabited (Finset node)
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
              (@vertex_round_pos ρ σ node node_dec_eq node_inhabited (Finset node)
                  (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                  (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                  dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                  linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@gedge_vertex ρ σ node node_dec_eq node_inhabited (Finset node)
                    (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                    (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                    dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                    linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ
                    χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@gedge_round ρ σ node node_dec_eq node_inhabited (Finset node)
                      (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                      (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                      dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                      linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ
                      χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@edge_src ρ σ node node_dec_eq node_inhabited (Finset node)
                        (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                        (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                        dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                        linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ
                        χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                      (@edge_dst ρ σ node node_dec_eq node_inhabited (Finset node)
                          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable
                          linearTable_dec_eq linearTable_inhabited
                          (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep χ_rep_lawful
                          σ_sub ρ_sub th st) →
                        (@edge_round ρ σ node node_dec_eq node_inhabited (Finset node)
                            (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                            (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                            dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                            linearTable linearTable_dec_eq linearTable_inhabited
                            (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep χ_rep_lawful
                            σ_sub ρ_sub th st) →
                          (@children_nonempty ρ σ node node_dec_eq node_inhabited (Finset node)
                              (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                              (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                              dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                              linearTable linearTable_dec_eq linearTable_inhabited
                              (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                              χ_rep_lawful σ_sub ρ_sub th st) →
                            (@commit_next_leader ρ σ node node_dec_eq node_inhabited (Finset node)
                                (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                                (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                                dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                                linearTable linearTable_dec_eq linearTable_inhabited
                                (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                                χ_rep_lawful σ_sub ρ_sub th st) →
                              (@commit_two_above ρ σ node node_dec_eq node_inhabited (Finset node)
                                  (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                                  (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                                  dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                                  linearTable linearTable_dec_eq linearTable_inhabited
                                  (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                                  χ_rep_lawful σ_sub ρ_sub th st) →
                                (@chain_prefix ρ σ node node_dec_eq node_inhabited (Finset node)
                                  (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                                  (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                                  dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                                  linearTable linearTable_dec_eq linearTable_inhabited
                                  (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                                  χ_rep_lawful σ_sub ρ_sub th st) := by
  classical
  unveil_named [gen_present, edge_dst, children_nonempty, commit_next_leader, commit_two_above] (assumptions := [vertex_empty, vertex_insert, vertex_choice, subdag_vertices, previous_round, previous_candidates, order_graph, linear_graph, descendant_domain, descendant_children, descendant_equation, descendant_read])
  let T : Theory node (Finset node) dagStore vertexSet linearTable :=
    { nodeCount := th.nodeCount, nodeIndex := th.nodeIndex, allNodes := th.allNodes, byz := th.byz,
      maxR := th.maxR, isQuorum := th.isQuorum, isBlocking := th.isBlocking, leader := th.leader,
      gst := th.gst, initialDag := th.initialDag, hasGenesis := th.hasGenesis, hasVertex := th.hasVertex,
      hasGenesisEdge := th.hasGenesisEdge, fromGenesis := th.fromGenesis, genesisLoop := th.genesisLoop,
      hasEdge := th.hasEdge, dagWellTyped := th.dagWellTyped, startDag := th.startDag,
      advanceDag := th.advanceDag, vertexMem := th.vertexMem, emptyVertices := th.emptyVertices,
      insertVertex := th.insertVertex, removeVertex := th.removeVertex, chooseVertex := th.chooseVertex,
      subdagVertices := th.subdagVertices, useDescendantEquations := th.useDescendantEquations,
      descendantDomain := th.descendantDomain, childrenOfSet := th.childrenOfSet,
      descendants := th.descendants, previousRound := th.previousRound, emptyMaximum := th.emptyMaximum,
      previousCandidates := th.previousCandidates, remainingVertices := th.remainingVertices,
      orderGraph := th.orderGraph, linearGraph := th.linearGraph, orderValue := th.orderValue,
      linearAt := th.linearAt, chosenLinear := th.chosenLinear, linearValue := th.linearValue }
  intro s ha hab hq hc hl1 hl2 hi
  obtain ⟨q1', hl1', hpre⟩ := sf_chain T h_vertex_empty h_vertex_insert h_subdag_vertices h_descendant_domain
    h_descendant_children h_descendant_equation h_descendant_read h_vertex_choice
    h_previous_candidates (fun g v => (h_previous_round g v).1) h_linear_graph st.graph a ha h_gen_present h_edge_dst h_children_nonempty
    (fun hv => h_commit_next_leader s a ha hq hc hv)
    (fun n hn => h_commit_two_above s a n ha hq hc hn) b q2 hab hl2
  have := sf_linear_unique T h_order_graph h_linear_graph st.graph _ q1 q1' hl1 hl1'
  subst this
  obtain ⟨t, rfl⟩ := hpre
  rw [List.getElem?_append_left hi]

@[veil]
theorem chain_mem_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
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
        (@gen_present ρ σ node node_dec_eq node_inhabited (Finset node)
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
              (@vertex_round_pos ρ σ node node_dec_eq node_inhabited (Finset node)
                  (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                  (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                  dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                  linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@gedge_vertex ρ σ node node_dec_eq node_inhabited (Finset node)
                    (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                    (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                    dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                    linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ
                    χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@gedge_round ρ σ node node_dec_eq node_inhabited (Finset node)
                      (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                      (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                      dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                      linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ
                      χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@edge_src ρ σ node node_dec_eq node_inhabited (Finset node)
                        (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                        (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                        dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                        linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ
                        χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                      (@edge_dst ρ σ node node_dec_eq node_inhabited (Finset node)
                          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable
                          linearTable_dec_eq linearTable_inhabited
                          (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep χ_rep_lawful
                          σ_sub ρ_sub th st) →
                        (@edge_round ρ σ node node_dec_eq node_inhabited (Finset node)
                            (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                            (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                            dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                            linearTable linearTable_dec_eq linearTable_inhabited
                            (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep χ_rep_lawful
                            σ_sub ρ_sub th st) →
                          (@children_nonempty ρ σ node node_dec_eq node_inhabited (Finset node)
                              (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                              (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                              dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                              linearTable linearTable_dec_eq linearTable_inhabited
                              (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                              χ_rep_lawful σ_sub ρ_sub th st) →
                            (@commit_next_leader ρ σ node node_dec_eq node_inhabited (Finset node)
                                (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                                (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                                dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                                linearTable linearTable_dec_eq linearTable_inhabited
                                (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                                χ_rep_lawful σ_sub ρ_sub th st) →
                              (@commit_two_above ρ σ node node_dec_eq node_inhabited (Finset node)
                                  (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                                  (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                                  dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                                  linearTable linearTable_dec_eq linearTable_inhabited
                                  (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                                  χ_rep_lawful σ_sub ρ_sub th st) →
                                (@chain_mem ρ σ node node_dec_eq node_inhabited (Finset node)
                                  (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                                  (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                                  dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                                  linearTable linearTable_dec_eq linearTable_inhabited
                                  (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                                  χ_rep_lawful σ_sub ρ_sub th st) := by
  classical
  unveil_named [gen_present, edge_dst, children_nonempty, commit_next_leader, commit_two_above] (assumptions := [vertex_empty, vertex_insert, vertex_choice, subdag_vertices, previous_round, previous_candidates, order_graph, linear_graph, descendant_domain, descendant_children, descendant_equation, descendant_read])
  let T : Theory node (Finset node) dagStore vertexSet linearTable :=
    { nodeCount := th.nodeCount, nodeIndex := th.nodeIndex, allNodes := th.allNodes, byz := th.byz,
      maxR := th.maxR, isQuorum := th.isQuorum, isBlocking := th.isBlocking, leader := th.leader,
      gst := th.gst, initialDag := th.initialDag, hasGenesis := th.hasGenesis, hasVertex := th.hasVertex,
      hasGenesisEdge := th.hasGenesisEdge, fromGenesis := th.fromGenesis, genesisLoop := th.genesisLoop,
      hasEdge := th.hasEdge, dagWellTyped := th.dagWellTyped, startDag := th.startDag,
      advanceDag := th.advanceDag, vertexMem := th.vertexMem, emptyVertices := th.emptyVertices,
      insertVertex := th.insertVertex, removeVertex := th.removeVertex, chooseVertex := th.chooseVertex,
      subdagVertices := th.subdagVertices, useDescendantEquations := th.useDescendantEquations,
      descendantDomain := th.descendantDomain, childrenOfSet := th.childrenOfSet,
      descendants := th.descendants, previousRound := th.previousRound, emptyMaximum := th.emptyMaximum,
      previousCandidates := th.previousCandidates, remainingVertices := th.remainingVertices,
      orderGraph := th.orderGraph, linearGraph := th.linearGraph, orderValue := th.orderValue,
      linearAt := th.linearAt, chosenLinear := th.chosenLinear, linearValue := th.linearValue }
  intro s ha hab hq hc hl
  obtain ⟨q1', hl1', hpre⟩ := sf_chain T h_vertex_empty h_vertex_insert h_subdag_vertices h_descendant_domain
    h_descendant_children h_descendant_equation h_descendant_read h_vertex_choice
    h_previous_candidates (fun g v => (h_previous_round g v).1) h_linear_graph st.graph a ha h_gen_present h_edge_dst h_children_nonempty
    (fun hv => h_commit_next_leader s a ha hq hc hv)
    (fun n hn => h_commit_two_above s a n ha hq hc hn) b q hab hl
  obtain ⟨t, rfl⟩ := hpre
  obtain ⟨_, hrest⟩ := (h_linear_graph _ _ _).1 hl1'
  rcases hrest with ⟨h, _⟩ | ⟨_, earlier, _, x, _, hq1⟩
  · cases h
  · refine ⟨(earlier ++ x).length, ?_⟩
    have hq1' : q1' = (earlier ++ x) ++ [Vertex.mk (th.leader a) a] := hq1
    rw [hq1', List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
    simp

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
        (@log_shape ρ σ node node_dec_eq node_inhabited (Finset node)
            (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
            (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
            dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
            linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@chain_prefix ρ σ node node_dec_eq node_inhabited (Finset node)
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
  unveil_named [log_shape, chain_prefix] (assumptions := [])
  intro hn1 hn2 i hi1 hi2
  rcases h_log_shape n1 hn1 with h1 | ⟨k1, hk1, ⟨s1, hq1, hc1⟩, hl1⟩
  · rw [h1] at hi1; simp at hi1
  rcases h_log_shape n2 hn2 with h2 | ⟨k2, hk2, ⟨s2, hq2, hc2⟩, hl2⟩
  · rw [h2] at hi2; simp at hi2
  rcases le_total k1 k2 with hle | hle
  · exact h_chain_prefix s1 k1 k2 _ _ i hk1 hle hq1 hc1 hl1 hl2 hi1
  · exact (h_chain_prefix s2 k2 k1 _ _ i hk2 hle hq2 hc2 hl2 hl1 hi2).symm

@[veil]
theorem Liveness_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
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
        (@live_round ρ σ node node_dec_eq node_inhabited (Finset node)
            (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
            (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
            dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
            linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@live_commit ρ σ node node_dec_eq node_inhabited (Finset node)
              (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
              (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
              dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
              linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@chain_mem ρ σ node node_dec_eq node_inhabited (Finset node)
                (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@Liveness ρ σ node node_dec_eq node_inhabited (Finset node)
                (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [live_round, live_commit, chain_mem] (assumptions := [])
  intro hr1 hrm hg hl n hn hrn
  obtain ⟨k, hk, hlk⟩ := h_live_round n r hn hr1 hg hl hrn
  obtain ⟨s, hs, hc⟩ := h_live_commit n r hn hr1 hg hl hrn
  exact h_chain_mem s r k _ hr1 hk hs hc hlk

@[veil]
theorem lin_value_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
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
        (@gen_present ρ σ node node_dec_eq node_inhabited (Finset node)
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
              (@vertex_round_pos ρ σ node node_dec_eq node_inhabited (Finset node)
                  (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                  (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                  dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                  linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@vertex_round_max ρ σ node node_dec_eq node_inhabited (Finset node)
                    (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                    (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                    dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                    linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ
                    χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@gedge_vertex ρ σ node node_dec_eq node_inhabited (Finset node)
                      (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                      (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                      dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                      linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ
                      χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@gedge_round ρ σ node node_dec_eq node_inhabited (Finset node)
                        (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                        (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                        dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                        linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ
                        χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                      (@round1_gedge ρ σ node node_dec_eq node_inhabited (Finset node)
                          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable
                          linearTable_dec_eq linearTable_inhabited
                          (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep χ_rep_lawful
                          σ_sub ρ_sub th st) →
                        (@edge_src ρ σ node node_dec_eq node_inhabited (Finset node)
                            (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                            (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                            dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                            linearTable linearTable_dec_eq linearTable_inhabited
                            (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep χ_rep_lawful
                            σ_sub ρ_sub th st) →
                          (@edge_dst ρ σ node node_dec_eq node_inhabited (Finset node)
                              (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                              (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                              dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                              linearTable linearTable_dec_eq linearTable_inhabited
                              (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                              χ_rep_lawful σ_sub ρ_sub th st) →
                            (@edge_round ρ σ node node_dec_eq node_inhabited (Finset node)
                                (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                                (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                                dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                                linearTable linearTable_dec_eq linearTable_inhabited
                                (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                                χ_rep_lawful σ_sub ρ_sub th st) →
                              (@children_nonempty ρ σ node node_dec_eq node_inhabited (Finset node)
                                  (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                                  (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                                  dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                                  linearTable linearTable_dec_eq linearTable_inhabited
                                  (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                                  χ_rep_lawful σ_sub ρ_sub th st) →
                                (@lin_value ρ σ node node_dec_eq node_inhabited (Finset node)
                                  (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                                  (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                                  dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                                  linearTable linearTable_dec_eq linearTable_inhabited
                                  (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                                  χ_rep_lawful σ_sub ρ_sub th st) := by
  intro th st has h_gen_present h_no_from_genesis h_no_genesis_loop h_vertex_round_pos h_vertex_round_max h_gedge_vertex h_gedge_round h_round1_gedge h_edge_src h_edge_dst h_edge_round h_children_nonempty
  have key := @sf_lin_value node node_dec_eq dagStore vertexSet linearTable
  have keyU := @sf_vertex_universe node node_dec_eq dagStore vertexSet linearTable
  have keyP := @sf_prev_leader node node_dec_eq dagStore vertexSet linearTable
  have keyS := @sf_subdag_iff node node_dec_eq dagStore vertexSet linearTable
  unveil_named [gen_present, no_from_genesis, no_genesis_loop, vertex_round_pos, vertex_round_max, gedge_vertex, gedge_round, round1_gedge, edge_src, edge_dst, edge_round, children_nonempty] (assumptions := [NodeIndexBounded, NodeIndexInjective, vertex_empty, vertex_insert, subdag_vertices, descendant_domain, descendant_children, descendant_equation, descendant_read, vertex_remove, vertex_choice, remaining_vertices, order_graph, order_value, linear_graph, linear_total, linear_select, linear_read, previous_round, previous_candidates])
  obtain ⟨U, hU0, hU⟩ := keyU th h_NodeIndexBounded h_NodeIndexInjective th.maxR
  have hSub := keyS th h_NodeIndexBounded h_NodeIndexInjective h_vertex_empty h_vertex_insert h_subdag_vertices h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read st.graph th.maxR h_gen_present h_no_genesis_loop h_no_from_genesis h_gedge_vertex h_gedge_round h_edge_src h_edge_dst h_edge_round h_vertex_round_max
  have hPL := keyP th h_vertex_choice h_previous_candidates (fun g v => (h_previous_round g v).1) st.graph
  exact key th U _ h_order_graph h_order_value h_vertex_remove h_vertex_choice h_remaining_vertices h_linear_graph h_linear_total h_linear_select h_linear_read st.graph th.maxR hU0 hU (fun _ _ => Iff.rfl) hSub (fun n b a x hx hxl hab => hPL n b a x hx hxl hab) h_gen_present h_edge_dst h_vertex_round_max h_vertex_round_pos h_round1_gedge h_children_nonempty n k

@[veil]
theorem CorrectNodeAdvance_live_round (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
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
        (@live_round ρ σ node node_dec_eq node_inhabited (Finset node)
          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
          linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  classical
  unveil_named [live_round, lin_value, lin_stable_advance, correct_vertex_le_round, gst_correct_edges, edge_dst] (assumptions := [dag_advance_edge, dag_advance_vertex, AllNodesContainsEveryNode, CorrectNodesFormQuorum, QuorumsAreMonotone, QuorumMinusByzantineIsBlocking, BlockingSetsIntersectQuorums])
  intro hself hr0 r hr1 hrm hrgt hd hq hgst _ _
  have h2r : 2 ≤ r := by omega
  have hfresh : th.hasVertex st.graph self r = false := by
    by_contra hc
    have := h_correct_vertex_le_round self r hself (by simpa using hc)
    omega
  have hstab : ∀ v q, th.linearGraph st.graph v q = true →
      th.linearGraph (th.advanceDag st.graph self r d) v q = true :=
    fun v q h => h_lin_stable_advance d v q self r h hfresh h2r hd
  split_ifs with hc
  · intro n ρ hn hρ1 hgρ hlρ hrn
    by_cases hsn : self = n
    · subst hsn
      simp only [if_true, eq_self_iff_true] at hrn ⊢
      refine ⟨r - 2, by omega, ?_⟩
      obtain ⟨s, hs, hsq⟩ := hc.2
      obtain ⟨x, hxs, hxb⟩ := sf_quorum_nonempty th h_QuorumMinusByzantineIsBlocking
        h_BlockingSetsIntersectQuorums s hsq
      have hx := (hs x).1 hxs
      rcases (h_dag_advance_edge d st.graph self r x (r-1) (th.leader (r-2)) (r-2)).1 hx.2 with he | ⟨_, h, _⟩
      · exact hstab _ _ (h_lin_value _ _ (h_edge_dst _ _ _ _ he))
      · omega
    · simp only [if_neg hsn] at hrn ⊢
      obtain ⟨k, hk, hl⟩ := h_live_round n ρ hn hρ1 hgρ hlρ hrn
      exact ⟨k, hk, hstab _ _ hl⟩
  · intro n ρ hn hρ1 hgρ hlρ hrn
    by_cases hsn : self = n
    · subst hsn
      simp only [if_true, eq_self_iff_true] at hrn ⊢
      by_cases hR : ρ + 2 ≤ st.roundOf self
      · obtain ⟨k, hk, hl⟩ := h_live_round self ρ hself hρ1 hgρ hlρ hR
        exact ⟨k, hk, hstab _ _ hl⟩
      · exfalso
        apply hc
        have hgr : th.gst ≤ r := by omega
        have hselfd : self ∈ d := hgst hgr self (h_AllNodesContainsEveryNode self) hself
        have hv := hd self hselfd
        have hle := h_correct_vertex_le_round self (r-1) hself hv
        have hrr : r = ρ + 2 := by omega
        subst hrr
        refine ⟨by omega, ?_⟩
        have e1 : ρ + 2 - 1 = ρ + 1 := by omega
        have e2 : ρ + 2 - 2 = ρ := by omega
        refine ⟨d.filter (fun x => th.hasEdge (th.advanceDag st.graph self (ρ+2) d) x (ρ+2-1) (th.leader (ρ+2-2)) (ρ+2-2) = true), ?_, ?_⟩
        · intro x
          simp [Finset.mem_filter]
        · apply h_QuorumsAreMonotone _ _ _ h_CorrectNodesFormQuorum
          intro x hx
          rw [Finset.mem_sdiff] at hx
          rw [Finset.mem_filter]
          have hxd := hgst hgr x hx.1 hx.2
          refine ⟨hxd, ?_⟩
          have hvx := hd x hxd
          rw [e1] at hvx
          have := h_gst_correct_edges x (th.leader ρ) (ρ+1) hx.2 hlρ (by omega) (by omega) hvx
          rw [e1, e2]
          rw [h_dag_advance_edge]
          left
          simpa using this
    · simp only [if_neg hsn] at hrn ⊢
      obtain ⟨k, hk, hl⟩ := h_live_round n ρ hn hρ1 hgρ hlρ hrn
      exact ⟨k, hk, hstab _ _ hl⟩

@[veil]
theorem lin_stable_start_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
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
        (@gen_present ρ σ node node_dec_eq node_inhabited (Finset node)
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
              (@vertex_round_pos ρ σ node node_dec_eq node_inhabited (Finset node)
                  (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                  (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                  dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                  linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@vertex_round_max ρ σ node node_dec_eq node_inhabited (Finset node)
                    (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                    (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                    dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                    linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ
                    χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@gedge_vertex ρ σ node node_dec_eq node_inhabited (Finset node)
                      (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                      (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                      dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                      linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ
                      χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@gedge_round ρ σ node node_dec_eq node_inhabited (Finset node)
                        (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                        (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                        dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                        linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ
                        χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                      (@edge_src ρ σ node node_dec_eq node_inhabited (Finset node)
                          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable
                          linearTable_dec_eq linearTable_inhabited
                          (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep χ_rep_lawful
                          σ_sub ρ_sub th st) →
                        (@edge_dst ρ σ node node_dec_eq node_inhabited (Finset node)
                            (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                            (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                            dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                            linearTable linearTable_dec_eq linearTable_inhabited
                            (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep χ_rep_lawful
                            σ_sub ρ_sub th st) →
                          (@edge_round ρ σ node node_dec_eq node_inhabited (Finset node)
                              (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                              (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                              dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                              linearTable linearTable_dec_eq linearTable_inhabited
                              (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                              χ_rep_lawful σ_sub ρ_sub th st) →
                            (@lin_stable_start ρ σ node node_dec_eq node_inhabited (Finset node)
                              (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                              (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                              dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                              linearTable linearTable_dec_eq linearTable_inhabited
                              (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                              χ_rep_lawful σ_sub ρ_sub th st) := by
  classical
  unveil_named [gen_present, no_from_genesis, no_genesis_loop, vertex_round_max, gedge_vertex, gedge_round, edge_src, edge_dst, edge_round] (assumptions := [NodeIndexBounded, NodeIndexInjective, vertex_set_ext, vertex_empty, vertex_insert, subdag_vertices, descendant_domain, descendant_children, descendant_equation, descendant_read, previous_round, previous_candidates, remaining_vertices, linear_graph, dag_start_genesis, dag_start_vertex, dag_start_edge, dag_start_other_edges, dag_start_from_genesis])
  let T : Theory node (Finset node) dagStore vertexSet linearTable :=
    { nodeCount := th.nodeCount, nodeIndex := th.nodeIndex, allNodes := th.allNodes, byz := th.byz,
      maxR := th.maxR, isQuorum := th.isQuorum, isBlocking := th.isBlocking, leader := th.leader,
      gst := th.gst, initialDag := th.initialDag, hasGenesis := th.hasGenesis, hasVertex := th.hasVertex,
      hasGenesisEdge := th.hasGenesisEdge, fromGenesis := th.fromGenesis, genesisLoop := th.genesisLoop,
      hasEdge := th.hasEdge, dagWellTyped := th.dagWellTyped, startDag := th.startDag,
      advanceDag := th.advanceDag, vertexMem := th.vertexMem, emptyVertices := th.emptyVertices,
      insertVertex := th.insertVertex, removeVertex := th.removeVertex, chooseVertex := th.chooseVertex,
      subdagVertices := th.subdagVertices, useDescendantEquations := th.useDescendantEquations,
      descendantDomain := th.descendantDomain, childrenOfSet := th.childrenOfSet,
      descendants := th.descendants, previousRound := th.previousRound, emptyMaximum := th.emptyMaximum,
      previousCandidates := th.previousCandidates, remainingVertices := th.remainingVertices,
      orderGraph := th.orderGraph, linearGraph := th.linearGraph, orderValue := th.orderValue,
      linearAt := th.linearAt, chosenLinear := th.chosenLinear, linearValue := th.linearValue }
  intro hL hfresh
  exact sf_lin_stable_start T h_NodeIndexBounded h_NodeIndexInjective h_vertex_set_ext h_vertex_empty h_vertex_insert h_subdag_vertices h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read h_previous_round h_previous_candidates h_remaining_vertices h_linear_graph h_dag_start_genesis h_dag_start_vertex h_dag_start_edge h_dag_start_other_edges h_dag_start_from_genesis st.graph th.maxR h_gen_present h_no_genesis_loop h_no_from_genesis h_gedge_vertex h_gedge_round h_edge_src h_edge_dst h_edge_round h_vertex_round_max s hfresh v q hL

@[veil]
theorem lin_stable_advance_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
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
        (@gen_present ρ σ node node_dec_eq node_inhabited (Finset node)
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
              (@vertex_round_pos ρ σ node node_dec_eq node_inhabited (Finset node)
                  (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                  (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                  dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                  linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@vertex_round_max ρ σ node node_dec_eq node_inhabited (Finset node)
                    (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                    (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                    dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                    linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ
                    χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@gedge_vertex ρ σ node node_dec_eq node_inhabited (Finset node)
                      (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                      (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                      dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                      linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ
                      χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@gedge_round ρ σ node node_dec_eq node_inhabited (Finset node)
                        (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                        (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                        dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable linearTable_dec_eq
                        linearTable_inhabited (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ
                        χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                      (@edge_src ρ σ node node_dec_eq node_inhabited (Finset node)
                          (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                          (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore dagStore_dec_eq
                          dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited linearTable
                          linearTable_dec_eq linearTable_inhabited
                          (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep χ_rep_lawful
                          σ_sub ρ_sub th st) →
                        (@edge_dst ρ σ node node_dec_eq node_inhabited (Finset node)
                            (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                            (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                            dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                            linearTable linearTable_dec_eq linearTable_inhabited
                            (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep χ_rep_lawful
                            σ_sub ρ_sub th st) →
                          (@edge_round ρ σ node node_dec_eq node_inhabited (Finset node)
                              (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                              (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                              dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                              linearTable linearTable_dec_eq linearTable_inhabited
                              (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                              χ_rep_lawful σ_sub ρ_sub th st) →
                            (@lin_stable_advance ρ σ node node_dec_eq node_inhabited (Finset node)
                              (@_root_.DagConsensusSailfish.proof_inst.nset_dec_eq node node_dec_eq)
                              (@_root_.DagConsensusSailfish.proof_inst.nset_inhabited node) dagStore
                              dagStore_dec_eq dagStore_inhabited vertexSet vertexSet_dec_eq vertexSet_inhabited
                              linearTable linearTable_dec_eq linearTable_inhabited
                              (@_root_.DagConsensusSailfish.proof_inst.nSet node node_dec_eq) χ χ_rep
                              χ_rep_lawful σ_sub ρ_sub th st) := by
  classical
  unveil_named [gen_present, no_from_genesis, no_genesis_loop, vertex_round_max, gedge_vertex, gedge_round, edge_src, edge_dst, edge_round] (assumptions := [NodeIndexBounded, NodeIndexInjective, vertex_set_ext, vertex_empty, vertex_insert, subdag_vertices, descendant_domain, descendant_children, descendant_equation, descendant_read, previous_round, previous_candidates, remaining_vertices, linear_graph, dag_advance_genesis, dag_advance_vertex, dag_advance_genesis_edges, dag_advance_edge, dag_advance_from_genesis])
  let T : Theory node (Finset node) dagStore vertexSet linearTable :=
    { nodeCount := th.nodeCount, nodeIndex := th.nodeIndex, allNodes := th.allNodes, byz := th.byz,
      maxR := th.maxR, isQuorum := th.isQuorum, isBlocking := th.isBlocking, leader := th.leader,
      gst := th.gst, initialDag := th.initialDag, hasGenesis := th.hasGenesis, hasVertex := th.hasVertex,
      hasGenesisEdge := th.hasGenesisEdge, fromGenesis := th.fromGenesis, genesisLoop := th.genesisLoop,
      hasEdge := th.hasEdge, dagWellTyped := th.dagWellTyped, startDag := th.startDag,
      advanceDag := th.advanceDag, vertexMem := th.vertexMem, emptyVertices := th.emptyVertices,
      insertVertex := th.insertVertex, removeVertex := th.removeVertex, chooseVertex := th.chooseVertex,
      subdagVertices := th.subdagVertices, useDescendantEquations := th.useDescendantEquations,
      descendantDomain := th.descendantDomain, childrenOfSet := th.childrenOfSet,
      descendants := th.descendants, previousRound := th.previousRound, emptyMaximum := th.emptyMaximum,
      previousCandidates := th.previousCandidates, remainingVertices := th.remainingVertices,
      orderGraph := th.orderGraph, linearGraph := th.linearGraph, orderValue := th.orderValue,
      linearAt := th.linearAt, chosenLinear := th.chosenLinear, linearValue := th.linearValue }
  intro hL hfresh h2 hd
  exact sf_lin_stable_advance T h_NodeIndexBounded h_NodeIndexInjective h_vertex_set_ext h_vertex_empty h_vertex_insert h_subdag_vertices h_descendant_domain h_descendant_children h_descendant_equation h_descendant_read h_previous_round h_previous_candidates h_remaining_vertices h_linear_graph h_dag_advance_genesis h_dag_advance_vertex h_dag_advance_genesis_edges h_dag_advance_edge h_dag_advance_from_genesis st.graph th.maxR h_gen_present h_no_genesis_loop h_no_from_genesis h_gedge_vertex h_gedge_round h_edge_src h_edge_dst h_edge_round h_vertex_round_max s r d hfresh h2 hd v q hL
end InVeilProofs

#shrink_vc_premises "results/ablation/abstraction/proofs/sailfish-bft-consensus-direct/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end DagConsensusSailfish
