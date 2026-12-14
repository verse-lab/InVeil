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
import VeilRefinement.Frontend
import VeilRefinement.TLA
import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FinSetOfTSet
import VeilChain
import ShrinkVCPremises

/-! Translation of `CordialMinersSpecification.tla` (Pranav Ghorpade,
pranavg5526/Reusable-Formal-Verification-of-DAG-based-Consensus
`9e4c9629eb283c7c34b6ffcf7956bc72a3e26e5d`), with the leader-consensus module it instantiates,
`GPCOrderingSpecification.tla`, and the properties `SafetyInv`, `LeaderConsistency` and
`LeaderMonotonicity`. The model follows the repaired copy `reference/tlc/CordialMinersSpecification.tla`:
`INSTANCE GPCOrderingProofs` read as `INSTANCE GPCOrderingSpecification`, `DummyVertex(p)` a
record (`|->` for `:`), and `x # u` in `Approves` (PORTING_NOTES.md, "Repairs of the source").

* Processes are the sort `proc` (`Proc == 1..n`); `faulty` and the instance's `faultyLC` are finite
  sets of processes (`procSet`, a `TLA.FinSet`).
* Rounds `Rounds == 0..(5*w)` are the range of the injective `rv` on the sort `rnd`; waves
  `Waves == 1..w` are the range of the injective `wv` on the sort `wave`.
* Blocks are the sort `block`: `Blocks` is a relation on it, and the string "Empty" of `DummyVertex`
  is the block `EmptyBlock`.
* `VertexSet` is a constant of the source, a set of records `[block, source, round, parents]`: here a
  constant finite set of the sort `vertex`, with the field reads `vBlock`, `vSource`, `vRound` and
  `vParents`. The sort also holds the string "Nil" that `ratifiedVertex` stores for "none", the vertex
  `Nil`, which is not in `VertexSet` (a string is not a record).
* `Observes` (`RECURSIVE`), `Approves`, `Ratifies` and `RatifiableWaveLeaders` depend on vertex
  values only, not on the state: each is a constant with its source definition as a law (for
  `Observes`, one unfolding). `RatifiableVertices(v)` is read through `Ratifies v`.
* `dag[p][r][q]` is the record of its two fields `dagV p r q` (`vertices`) and `dagR p r q`
  (`ratifiedVertex`).
* `{q \in Proc : \E z \in A : z.source = q}`, the sources of a set of vertices, is `Sources A`.
* `leaderReachablity[p][w]` is the record of its two fields `lrExists p w` and `lrEdges p w`;
  `leaderSeq[p]` is `lsCurrent p` and `lsLast p`. Sequences of waves are a `TLA.TSeq` sort. -/

veil module CordialMiners

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type proc
type procSet
type rnd
type wave
type block
type vertex
type vset
type wseq
instantiate ps : TLA.FinSet proc procSet
instantiate vs : TSet vertex vset
instantiate vsl : TLA.LawfulTSet vertex vset
instantiate wsq : TLA.TSeq wave wseq
open TLA

-- CONSTANT n; Proc == 1..n is the sort `proc`, `AllProcs` as a set.
immutable individual n : Int
immutable individual AllProcs : procSet
-- The union of two sets of processes (the laws below).
immutable function procUnion : procSet → procSet → procSet
-- CONSTANT f
immutable individual f : Int
-- CONSTANT w; Rounds == 0..(5*w) through `rv`, Waves == 1..w through `wv`.
immutable individual w : Int
immutable function rv : rnd → Int
immutable function wv : wave → Int
-- The round 5*x-4 of the leader vertex of wave x, read by ReadyWave(p, x).
immutable function leaderRound : wave → rnd
-- CONSTANT Blocks; the string "Empty".
immutable relation Blocks : block → Bool
immutable individual EmptyBlock : block
-- CONSTANT VertexSet, and the field reads of its records.
immutable individual VertexSet : vset
immutable function vBlock : vertex → block
immutable function vSource : vertex → proc
immutable function vRound : vertex → rnd
immutable function vParents : vertex → vset
-- DummyVertex(p) == [block |-> "Empty", source |-> p, round |-> 0, parents |-> {}]
immutable function DummyVertex : proc → vertex
-- The string "Nil".
immutable individual Nil : vertex
-- CONSTANT ChooseLeader(_), applied to waves.
immutable function ChooseLeader : wave → proc
-- RECURSIVE Observes(_, _)
immutable relation Observes : vertex → vertex → Bool
-- {q \in Proc : \E z \in A : z.source = q}
immutable function Sources : vset → procSet
-- Approves(v, u), Ratifies(v, u) and RatifiableWaveLeaders(v)
immutable relation Approves : vertex → vertex → Bool
immutable relation Ratifies : vertex → vertex → Bool
immutable relation RatifiableWaveLeaders : vertex → wave → Bool

-- VARIABLE dag: dag[p][r][q] is the record [vertices |-> dagV p r q, ratifiedVertex |-> dagR p r q].
function dagV : proc → rnd → proc → vset
function dagR : proc → rnd → proc → vertex
-- VARIABLE faulty
individual faulty : procSet
-- The leader-consensus variables: commitWithRef, decidedWave, leaderReachablity, leaderSeq, and its
-- `faulty`, faultyLC.
function commitWithRef : proc → wave → wseq
function decidedWave : proc → Int
relation lrExists : proc → wave → Bool
relation lrEdges : proc → wave → wave → Bool
function lsCurrent : proc → wseq
function lsLast : proc → wseq
individual faultyLC : procSet

#gen_state

-- ASSUME nAs == n \in Nat \ {0}
assumption [nAs] 1 ≤ n
-- ASSUME fAs == f \in Nat
assumption [fAs] 0 ≤ f
-- ASSUME FailureBoundAs == 3*f < n
assumption [FailureBoundAs] 3 * f < n
-- ASSUME wAs == w \in Nat \ {0}
assumption [wAs] 1 ≤ w
-- ASSUME DVinVSAs == \A p \in Proc: DummyVertex(p) \in VertexSet
assumption [DVinVSAs] ∀ p : proc, DummyVertex p ∈ VertexSet
-- ASSUME VertexSetTypeAs ==
--          VertexSet \in SUBSET([block : Blocks,
--                                source : Proc,
--                                round : Rounds,
--                                parents : SUBSET(VertexSet)])
-- The source and round of a vertex are in Proc and Rounds by their sorts.
assumption [VertexSetTypeAs] ∀ v : vertex, v ∈ VertexSet →
  Blocks (vBlock v) ∧ ∀ x : vertex, x ∈ vParents v → x ∈ VertexSet

-- The encoding. `proc` is Proc (`AllProcs`, n members); `rnd` and `wave` index Rounds and Waves one
-- to one.
assumption [AllProcs_all] ∀ p : proc, FinSet.mem p AllProcs
assumption [AllProcs_card] FinSet.card AllProcs = n
assumption [rv_range] ∀ r : rnd, 0 ≤ rv r ∧ rv r ≤ 5 * w
assumption [rv_onto] ∀ x : Int, 0 ≤ x → x ≤ 5 * w → ∃ r : rnd, rv r = x
assumption [rv_injective] ∀ r s : rnd, rv r = rv s → r = s
assumption [wv_range] ∀ x : wave, 1 ≤ wv x ∧ wv x ≤ w
assumption [wv_onto] ∀ x : Int, 1 ≤ x → x ≤ w → ∃ y : wave, wv y = x
assumption [wv_injective] ∀ x y : wave, wv x = wv y → x = y
assumption [leaderRound_def] ∀ x : wave, rv (leaderRound x) = 5 * wv x - 4
-- DummyVertex(p)'s fields.
assumption [DummyVertex_fields] ∀ p : proc,
  vBlock (DummyVertex p) = EmptyBlock ∧ vSource (DummyVertex p) = p ∧
    rv (vRound (DummyVertex p)) = 0 ∧ vParents (DummyVertex p) = TSet.empty
-- A record is its fields: two members of VertexSet with the same fields are equal.
assumption [vertex_ext] ∀ u v : vertex, u ∈ VertexSet → v ∈ VertexSet →
  vBlock u = vBlock v → vSource u = vSource v → vRound u = vRound v → vParents u = vParents v → u = v
-- The string "Nil" is not a record, so not in VertexSet.
assumption [Nil_notin_VertexSet] ¬ Nil ∈ VertexSet
-- Sources(A) == {q \in Proc : \E z \in A : z.source = q}
assumption [Sources_def] ∀ (A : vset) (q : proc), FinSet.mem q (Sources A) ↔ ∃ z : vertex, z ∈ A ∧ vSource z = q

-- RECURSIVE Observes(_, _)
-- Observes(v, u) ==
--   IF v = u
--   THEN TRUE
--   ELSE IF v.round = 0
--        THEN FALSE
--        ELSE \E x \in v.parents : Observes(x, u)
assumption [Observes_def] ∀ v u : vertex, Observes v u ↔
  v = u ∨ (rv (vRound v) ≠ 0 ∧ ∃ x : vertex, x ∈ vParents v ∧ Observes x u)

-- Approves(v, u) ==
--   /\ Observes(v, u)
--   /\ \A x \in VertexSet: ( /\ x # u /\ x.round = u.round
--                            /\ x.source = u.source)
--                             => ~Observes(v, x)
-- (with the repair `x # u`, PORTING_NOTES.md)
assumption [Approves_def] ∀ v u : vertex, Approves v u ↔
  Observes v u ∧ ∀ x : vertex, x ∈ VertexSet →
    (x ≠ u ∧ vRound x = vRound u ∧ vSource x = vSource u) → ¬ Observes v x

-- Ratifies(v, u) ==
--   \E A \in SUBSET(VertexSet):
--               /\ Cardinality({q \in Proc: (\E z \in A: z.source = q)}) = n-f
--               /\ \A z \in A: Observes(v, z) /\ Approves(z, u)
assumption [Ratifies_def] ∀ v u : vertex, Ratifies v u ↔
  ∃ A : vset, (∀ z : vertex, z ∈ A → z ∈ VertexSet) ∧ FinSet.card (Sources A) = n - f ∧
    ∀ z : vertex, z ∈ A → Observes v z ∧ Approves z u

-- RatifiableVertices(v) == {u \in VertexSet : Ratifies(v, u)}
-- RatifiableWaveLeaders(v) ==
--   {z \in Waves: \E u \in RatifiableVertices(v) :
--                /\ u.round = 5*z-4
--                /\ u.source = ChooseLeader(z)}
assumption [RatifiableWaveLeaders_def] ∀ (v : vertex) (z : wave), RatifiableWaveLeaders v z ↔
  ∃ u : vertex, u ∈ VertexSet ∧ (Ratifies v u ∧ rv (vRound u) = 5 * wv z - 4 ∧ vSource u = ChooseLeader z)

-- TLA+ finite sets of processes: extensionality, {}, \cup {x}, \cap, \cup and Cardinality (the finite-set
-- laws of `FiniteSetTheorems`). Sets of vertices are
-- Veil's `TSet`, whose laws `TSet` and `TLA.LawfulTSet` state.
assumption [procSet_ext] ∀ (a b : procSet), (∀ x : proc, FinSet.mem x a = FinSet.mem x b) → a = b
assumption [procSet_mem_empty] ∀ x : proc, ¬ FinSet.mem x (FinSet.empty : procSet)
assumption [procSet_mem_insert] ∀ (x y : proc) (s : procSet),
  FinSet.mem x (FinSet.insert y s) ↔ x = y ∨ FinSet.mem x s
assumption [procSet_card_nonneg] ∀ s : procSet, 0 ≤ FinSet.card s
assumption [procSet_card_empty] FinSet.card (FinSet.empty : procSet) = 0
assumption [procSet_card_insert] ∀ (x : proc) (s : procSet),
  FinSet.card (FinSet.insert x s) = FinSet.card s + if FinSet.mem x s then 0 else 1
assumption [procSet_mem_inter] ∀ (x : proc) (a b : procSet),
  FinSet.mem x (FinSet.inter a b) ↔ FinSet.mem x a ∧ FinSet.mem x b
assumption [procSet_mem_union] ∀ (x : proc) (a b : procSet),
  FinSet.mem x (procUnion a b) ↔ FinSet.mem x a ∨ FinSet.mem x b
assumption [procSet_card_zero] ∀ s : procSet, FinSet.card s = 0 ↔ ∀ x : proc, ¬ FinSet.mem x s
assumption [procSet_card_subset] ∀ (a b : procSet),
  (∀ x : proc, FinSet.mem x a → FinSet.mem x b) → FinSet.card a ≤ FinSet.card b
assumption [procSet_card_union_inter] ∀ (a b : procSet),
  FinSet.card (procUnion a b) + FinSet.card (FinSet.inter a b) = FinSet.card a + FinSet.card b
-- TLA+ sequences of waves: <<>>, Len, s[i] and Append.
assumption [wseq_len_nonneg] ∀ s : wseq, 0 ≤ TSeq.len s
assumption [wseq_len_empty] TSeq.len (TSeq.empty : wseq) = 0
assumption [wseq_len_append] ∀ (s : wseq) (e : wave), TSeq.len (TSeq.append s e) = TSeq.len s + 1
assumption [wseq_nth_append_lt] ∀ (s : wseq) (e : wave) (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.append s e) i = TSeq.nth s i
assumption [wseq_nth_append_last] ∀ (s : wseq) (e : wave),
  TSeq.nth (TSeq.append s e) (TSeq.len s + 1) = e

-- Init ==
--   /\ dag = [p \in Proc |-> [r \in Rounds |-> [q \in Proc |->
--             [vertices |-> IF r = 0 THEN {DummyVertex(q)} ELSE {},
--              ratifiedVertex |-> "Nil"]]]]
--   /\ faulty = {}
--   /\ LeaderConsensus!Init
-- GPCOrderingSpecification: Init == InitCommitWithRef /\ InitDecidedWave /\ InitLeaderReachability
--                                   /\ InitLeaderSeq /\ InitFaulty
-- InitCommitWithRef == commitWithRef = [p \in ProcessorSet |-> [w \in WaveSet |-> <<>>]]
-- InitDecidedWave == decidedWave = [p \in ProcessorSet |-> 0]
-- InitLeaderReachability == leaderReachablity = [p \in ProcessorSet |->
--    [w \in WaveSet |->[exists |-> FALSE, edges |-> {}]]]
-- InitLeaderSeq == leaderSeq = [p \in ProcessorSet |-> [current |-> <<>>, last |-> <<>>]]
-- InitFaulty == faulty = {} (the instance's faultyLC)
after_init {
  dagV P R Q := if rv R = 0 then TSet.insert (DummyVertex Q) TSet.empty else TSet.empty
  dagR P R Q := Nil
  faulty := FinSet.empty
  commitWithRef P K := TSeq.empty
  decidedWave P := (0 : Int)
  lrExists P K := false
  lrEdges P K X := false
  lsCurrent P := TSeq.empty
  lsLast P := TSeq.empty
  faultyLC := FinSet.empty
}

-- SequenceOps: IsPrefix(s,t) == \E u \in Seq(Range(t)) : t = s \o u, that is, s is no longer than t
-- and agrees with t on 1..Len(s) (PORTING_NOTES.md).
ghost relation IsPrefix (s t : wseq) :=
  TSeq.len s ≤ TSeq.len t ∧ ∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i

-- Next ==
--   \E p \in Proc, v \in VertexSet, A \in SUBSET(VertexSet):
--      \/ ProcessFailureTn(p)
--      \/ AddVertexTn(p, v)
--      \/ RatifyVertexTn(p, v, A)
-- One action per disjunct, with `p` as its parameter. `v` is chosen from VertexSet; `A`, which no
-- update reads, is RatifyVertexTn's guard `\E A \in SUBSET(VertexSet)`. VertexSet and its powerset
-- are never empty (DVinVSAs), so the quantifiers a disjunct does not read are no guard.

-- ProcessFailureTn(p) ==
--   /\ Cardinality(faulty) < f
--   /\ p \notin faulty
--   /\ faulty' = faulty \cup {p}
--   /\ LeaderConsensus!ProcessFailureTn(p)
--   /\ UNCHANGED <<dag>>
-- GPCOrderingSpecification:
-- ProcessFailureTn(p) ==
--    /\ Cardinality(faulty) < f
--    /\ p \notin faulty
--    /\ faulty' = faulty \cup {p}
--    /\ UNCHANGED <<commitWithRef, decidedWave, leaderReachablity, leaderSeq>>
-- (its `faulty` is faultyLC).
action ProcessFailureTn (p : proc) {
  require FinSet.card faulty < f
  require ¬ FinSet.mem p faulty
  require FinSet.card faultyLC < f
  require ¬ FinSet.mem p faultyLC
  faulty := FinSet.insert p faulty
  faultyLC := FinSet.insert p faultyLC
}

-- AddVertexTn(p, v) ==
--   /\ p \notin faulty =>
--      (/\ \E u \in v.parents: u.round = v.round - 1 /\ v.source = u.source
--       /\ \E Q \in SUBSET(Proc): /\ Cardinality(Q) = n-f
--                                 /\ \A q \in Q: \E u \in v.parents :
--                                      u.source = q /\ u.round = v.round-1
--       /\ \A u \in v.parents: u \in dag[p][u.round][u.source].vertices
--       /\ v.source = p =>  /\ dag[v.source][v.round][v.source].vertices = {}
--                           /\ \A u \in VertexSet :
--                              u \in dag[p][u.round][u.source].vertices
--                               => Observes(v, u) /\ u.round < v.round )
--   /\ dag' = [a \in Proc |-> [r \in Rounds |-> [b \in Proc |->
--             IF a = p /\ r = v.round /\ b = v.source
--             THEN [vertices |-> dag[p][v.round][v.source].vertices \cup {v},
--                 ratifiedVertex |-> dag[p][v.round][v.source].ratifiedVertex]
--             ELSE dag[a][r][b]]]]
--   /\ v.source # p /\ v.source \notin faulty
--       => v \in dag[v.source][v.round][v.source].vertices
--   /\ UNCHANGED <<faulty>>
--   /\ IF p \notin faulty
--      THEN IF v.source = p /\ v.round > 0 /\ (v.round % 5) = 0
--           THEN ReadyWave(p, (v.round \div 5))
--           ELSE UNCHANGED LeaderConsensus!vars
--      ELSE UNCHANGED LeaderConsensus!vars
-- ReadyWave(p, x) ==
--   IF (/\ dag[p][5*x-4][ChooseLeader(x)].ratifiedVertex \in VertexSet
--       /\ \E Q \in SUBSET(VertexSet):
--               /\ Cardinality({q \in Proc: (\E u \in Q: u.source = q)}) = n-f
--               /\ \A u \in Q :
--                  Ratifies(u, dag[p][5*x-4][ChooseLeader(w)].ratifiedVertex))
--   THEN LeaderConsensus!UpdateDecidedWaveTn(p, x)
--   ELSE UNCHANGED LeaderConsensus!vars
-- GPCOrderingSpecification:
-- UpdateDecidedWaveTn(p, w) ==
--    /\ p \notin faulty =>
--       (/\ leaderReachablity[p][w].exists = TRUE              \* condition1
--        /\ w >= decidedWave[p]                                \* condition2
--        /\ \A x \in WaveSet:                                  \* condition3
--            x > w => leaderReachablity[p][x].exists = FALSE
--        /\ \A q \in ProcessorSet, x \in WaveSet:              \* condition4 ""
--             x > w  /\ leaderReachablity[q][x].exists = TRUE =>
--               w \in leaderReachablity[q][x].edges)
--    /\ decidedWave' = [decidedWave EXCEPT ![p] = w]
--    /\ leaderSeq' = [leaderSeq EXCEPT
--          ![p] = [current |-> commitWithRef[p][w], last |-> leaderSeq[p].current]]
--    /\ UNCHANGED <<commitWithRef, leaderReachablity, faulty>>
-- (its `faulty` is faultyLC; its `w` is ReadyWave's `x`). The `dag'` update changes only
-- `vertices`, and every read is of the old state: the guard on `v.source`'s DAG comes before the
-- update (it reads another process's DAG), and ReadyWave reads `ratifiedVertex`, which the action
-- does not change. ReadyWave's `ChooseLeader(w)` is kept as written: `w` is the constant, the number
-- of waves (PORTING_NOTES.md, "ReadyWave's ChooseLeader(w)").
action AddVertexTn (p : proc) {
  let v : vertex :| v ∈ VertexSet
  require ¬ FinSet.mem p faulty →
    ((∃ u : vertex, u ∈ vParents v ∧ (rv (vRound u) = rv (vRound v) - 1 ∧ vSource v = vSource u)) ∧
      (∃ Q : procSet, FinSet.card Q = n - f ∧ ∀ q : proc, FinSet.mem q Q →
        ∃ u : vertex, u ∈ vParents v ∧ (vSource u = q ∧ rv (vRound u) = rv (vRound v) - 1)) ∧
      (∀ u : vertex, u ∈ vParents v → u ∈ dagV p (vRound u) (vSource u)) ∧
      (vSource v = p → dagV (vSource v) (vRound v) (vSource v) = TSet.empty ∧
        ∀ u : vertex, u ∈ VertexSet → u ∈ dagV p (vRound u) (vSource u) →
          Observes v u ∧ rv (vRound u) < rv (vRound v)))
  require vSource v ≠ p ∧ ¬ FinSet.mem (vSource v) faulty →
    v ∈ dagV (vSource v) (vRound v) (vSource v)
  dagV p (vRound v) (vSource v) := TSet.insert v (dagV p (vRound v) (vSource v))
  if ¬ FinSet.mem p faulty then
    if vSource v = p ∧ rv (vRound v) > 0 ∧ rv (vRound v) % 5 = 0 then
      let x : wave :| wv x = rv (vRound v) / 5
      let xw : wave :| wv xw = w
      if dagR p (leaderRound x) (ChooseLeader x) ∈ VertexSet ∧
          ∃ Q : vset, (∀ u : vertex, u ∈ Q → u ∈ VertexSet) ∧ FinSet.card (Sources Q) = n - f ∧
            ∀ u : vertex, u ∈ Q → Ratifies u (dagR p (leaderRound x) (ChooseLeader xw)) then
        require ¬ FinSet.mem p faultyLC →
          (lrExists p x ∧ wv x ≥ decidedWave p ∧ (∀ y : wave, wv y > wv x → ¬ lrExists p y) ∧
            ∀ (q : proc) (y : wave), wv y > wv x ∧ lrExists q y → lrEdges q y x)
        decidedWave p := wv x
        lsLast p := lsCurrent p
        lsCurrent p := commitWithRef p x
}

-- RatifyVertexTn(p, v, A) ==
--   /\ dag[p][v.round][v.source].ratifiedVertex = "Nil"
--   /\ \A u \in RatifiableVertices(v) : u = dag[p][u.round][u.source].ratifiedVertex
--   /\ v \in dag[p][v.round][v.source].vertices
--   /\ \A u \in A: u \in dag[p][u.round][u.source].vertices /\ Approves(u, v)
--   /\ Cardinality({q \in Proc: (\E u \in A: u.source = q)}) = n-f
--   /\ dag' = [a \in Proc |-> [r \in Rounds |-> [b \in Proc |->
--                IF a = p /\ r = v.round /\ b = v.source
--                THEN [vertices |-> dag[a][r][b].vertices,
--                      ratifiedVertex |-> v]
--                ELSE dag[a][r][b]]]]
--   /\ UNCHANGED <<faulty>>
--   /\ IF v.round % 5 = 1 /\ v.source = ChooseLeader((v.round \div 5)+1)
--      THEN LeaderConsensus!UpdateWaveTn(p,
--             (v.round \div 5)+1, RatifiableWaveLeaders(v))
--      ELSE UNCHANGED LeaderConsensus!vars
-- GPCOrderingSpecification:
-- max(E) == IF E # {} /\ Cardinality(E) \in Nat THEN CHOOSE x \in E: \A y \in E: y <= x ELSE "Error"
-- UpdateWaveTn(p, w, E) ==
--    /\ p \notin faulty =>
--       (/\ leaderReachablity[p][w].exists = FALSE             \* condition1
--        /\ \A x \in E : leaderReachablity[p][x].exists = TRUE \* condition2
--        /\ \A x \in E : x < w                                 \* condition3
--        /\ \A q \in ProcessorSet:                             \* condition4 "q \notin faulty"
--             leaderReachablity[q][w].exists = TRUE
--                => leaderReachablity[q][w].edges = E
--        /\ \A q \in ProcessorSet:                             \* condition5 "q \notin faulty"
--           decidedWave[q] # 0 /\ decidedWave[q] < w => decidedWave[q] \in E)
--    /\ commitWithRef' = [commitWithRef EXCEPT ![p][w] =
--             IF E = {} THEN <<w>> ELSE Append(commitWithRef[p][max(E)], w)]
--    /\ leaderReachablity' = [leaderReachablity EXCEPT ![p][w] = [exists |-> TRUE, edges |-> E]]
--    /\ UNCHANGED <<decidedWave, leaderSeq, faulty>>
-- (its `faulty` is faultyLC; its `w` is the wave `x` below). `A` is the guard
-- `\E A \in SUBSET(VertexSet)` from Next (no update reads it), with its conjuncts in the order of
-- Ratifies'. The guard `v \in dag[p][v.round][v.source].vertices` is checked second: the guards are a
-- conjunction. <<x>> is Append(<<>>, x). max(E) is the greatest wave of the nonempty E. UpdateWaveTn
-- reads no `dag`, and E = RatifiableWaveLeaders(v) depends on `v` only.
action RatifyVertexTn (p : proc) {
  let v : vertex :| v ∈ VertexSet
  require dagR p (vRound v) (vSource v) = Nil
  require v ∈ dagV p (vRound v) (vSource v)
  require ∀ u : vertex, u ∈ VertexSet → Ratifies v u → u = dagR p (vRound u) (vSource u)
  require ∃ A : vset, (∀ u : vertex, u ∈ A → u ∈ VertexSet) ∧ FinSet.card (Sources A) = n - f ∧
    ∀ u : vertex, u ∈ A → u ∈ dagV p (vRound u) (vSource u) ∧ Approves u v
  dagR p (vRound v) (vSource v) := v
  if rv (vRound v) % 5 = 1 ∧ ∃ x : wave, wv x = rv (vRound v) / 5 + 1 ∧ vSource v = ChooseLeader x then
    let x : wave :| wv x = rv (vRound v) / 5 + 1
    require ¬ FinSet.mem p faultyLC →
      (¬ lrExists p x ∧ (∀ y : wave, RatifiableWaveLeaders v y → lrExists p y) ∧
        (∀ y : wave, RatifiableWaveLeaders v y → wv y < wv x) ∧
        (∀ q : proc, lrExists q x → ∀ y : wave, lrEdges q x y ↔ RatifiableWaveLeaders v y) ∧
        ∀ q : proc, decidedWave q ≠ 0 ∧ decidedWave q < wv x →
          ∃ y : wave, wv y = decidedWave q ∧ RatifiableWaveLeaders v y)
    if ∃ y : wave, RatifiableWaveLeaders v y then
      let mx : wave :| RatifiableWaveLeaders v mx ∧
        ∀ y : wave, RatifiableWaveLeaders v y → wv y ≤ wv mx
      commitWithRef p x := TSeq.append (commitWithRef p mx) x
    else
      commitWithRef p x := TSeq.append TSeq.empty x
    lrEdges p x Y := RatifiableWaveLeaders v Y
    lrExists p x := true
}

-- SafetyInv ==
--   \A p \in Proc, q \in Proc, r \in Rounds, o \in Proc:
--      (/\ p \notin faulty
--       /\ dag[p][r][o].ratifiedVertex # "Nil"
--       /\ q \notin faulty
--       /\ dag[q][r][o].ratifiedVertex # "Nil")
--        => dag[p][r][o].ratifiedVertex = dag[q][r][o].ratifiedVertex
safety [SafetyInv] ∀ (p q : proc) (r : rnd) (o : proc),
  ¬ FinSet.mem p faulty ∧ dagR p r o ≠ Nil ∧ ¬ FinSet.mem q faulty ∧ dagR q r o ≠ Nil →
    dagR p r o = dagR q r o

-- LeaderMonotonicity ==
--    \A p \in Proc: p \notin faultyLC =>
--       LeaderConsensus!IsPrefix(leaderSeq[p].last, leaderSeq[p].current)
safety [LeaderMonotonicity] ∀ p : proc, ¬ FinSet.mem p faultyLC → IsPrefix (lsLast p) (lsCurrent p)

-- LeaderConsistency ==
--    \A p, q \in Proc:
--     p \notin faultyLC /\ q \notin faultyLC /\ decidedWave[p] <= decidedWave[q] =>
--          LeaderConsensus!IsPrefix(leaderSeq[p].current, leaderSeq[q].current)
safety [LeaderConsistency] ∀ (p q : proc),
  ¬ FinSet.mem p faultyLC ∧ ¬ FinSet.mem q faultyLC ∧ decidedWave p ≤ decidedWave q →
    IsPrefix (lsCurrent p) (lsCurrent q)

-- The build's draft invariant
-- ===== Laws of vertex sets (TSet): the SMT query does not receive the TSet instance's laws =====
invariant [vset_mem_insert] ∀ (x y : vertex) (s : vset), x ∈ TSet.insert y s ↔ x = y ∨ x ∈ s
invariant [vset_mem_empty] ∀ (x : vertex), ¬ x ∈ (TSet.empty : vset)
derive [vset_mem_insert] from []
derive [vset_mem_empty] from []

-- ===== DAG part: SafetyInv =====
-- every vertex in a DAG slot belongs to that slot and to VertexSet
invariant [dag_slot_round] ∀ (p : proc) (r : rnd) (o : proc) (u : vertex), u ∈ dagV p r o → vRound u = r
invariant [dag_slot_source] ∀ (p : proc) (r : rnd) (o : proc) (u : vertex), u ∈ dagV p r o → vSource u = o
invariant [dag_in_VS] ∀ (p : proc) (r : rnd) (o : proc) (u : vertex), u ∈ dagV p r o → u ∈ VertexSet
-- a vertex of a non-faulty source, in anyone's DAG, is in the source's own DAG
invariant [dag_own] ∀ (p : proc) (r : rnd) (o : proc) (u : vertex),
  u ∈ dagV p r o → ¬ FinSet.mem o faulty → u ∈ dagV o r o
-- a non-faulty process has at most one vertex of its own per round
invariant [own_unique] ∀ (s : proc) (r : rnd) (a b : vertex),
  ¬ FinSet.mem s faulty → a ∈ dagV s r s → b ∈ dagV s r s → a = b
-- a non-faulty process's own later vertices observe its own earlier ones
invariant [own_order] ∀ (s : proc) (r1 r2 : rnd) (a b : vertex),
  ¬ FinSet.mem s faulty → a ∈ dagV s r1 s → b ∈ dagV s r2 s → rv r1 < rv r2 → Observes b a
-- Observes is transitive from any vertex of a non-faulty DAG (its parents were added before it)
invariant [obs_trans] ∀ (s : proc) (r : rnd) (o : proc) (a b c : vertex),
  ¬ FinSet.mem s faulty → a ∈ dagV s r o → Observes a b → Observes b c → Observes a c
-- a ratified vertex of a non-faulty process has an approving quorum in its DAG
invariant [rat_quorum] ∀ (p : proc) (r : rnd) (o : proc), ¬ FinSet.mem p faulty → dagR p r o ≠ Nil →
  ∃ A : vset, (∀ u : vertex, u ∈ A → u ∈ VertexSet) ∧ FinSet.card (Sources A) = n - f ∧
    ∀ u : vertex, u ∈ A → u ∈ dagV p (vRound u) (vSource u) ∧ Approves u (dagR p r o)
-- ratified vertices are in their slot and in VertexSet
invariant [rat_round] ∀ (p : proc) (r : rnd) (o : proc), dagR p r o ≠ Nil → vRound (dagR p r o) = r
invariant [rat_source] ∀ (p : proc) (r : rnd) (o : proc), dagR p r o ≠ Nil → vSource (dagR p r o) = o
invariant [rat_in_VS] ∀ (p : proc) (r : rnd) (o : proc), dagR p r o ≠ Nil → dagR p r o ∈ VertexSet
-- at most f faulty processes; both copies of the faulty set agree
invariant [faulty_card] FinSet.card faulty ≤ f
invariant [faulty_same] ∀ (x : proc), FinSet.mem x faulty ↔ FinSet.mem x faultyLC
-- two (n-f)-quorums share a member outside any set of at most f processes
invariant [quorum_inter] ∀ (a b c : procSet), FinSet.card a = n - f → FinSet.card b = n - f →
  FinSet.card c ≤ f → ∃ s : proc, FinSet.mem s a ∧ FinSet.mem s b ∧ ¬ FinSet.mem s c
derive [quorum_inter] from []
-- vertices of one non-faulty source (in any DAG) approve at most one vertex per slot
invariant [approve_unique] ∀ (p q s : proc) (r1 r2 : rnd) (z1 z2 v1 v2 : vertex),
  ¬ FinSet.mem s faulty → z1 ∈ dagV p r1 s → z2 ∈ dagV q r2 s →
  Approves z1 v1 → Approves z2 v2 → v1 ∈ VertexSet → v2 ∈ VertexSet →
  vRound v1 = vRound v2 → vSource v1 = vSource v2 → v1 = v2
derive [approve_unique] from [dag_own, own_unique, own_order, obs_trans]
derive [SafetyInv] from [rat_quorum, approve_unique, quorum_inter, faulty_card, rat_round, rat_source, rat_in_VS]

-- ===== Leader-consensus part: LeaderMonotonicity, LeaderConsistency =====
-- edges of a non-faulty process point to its own existing, lower waves
invariant [edge_exists] ∀ (p : proc) (x y : wave), ¬ FinSet.mem p faultyLC → lrEdges p x y → lrExists p y
invariant [edge_lower] ∀ (p : proc) (x y : wave), ¬ FinSet.mem p faultyLC → lrEdges p x y → wv y < wv x
-- non-faulty processes agree on the edges and the commit sequence of a wave they both have
invariant [edges_agree] ∀ (p q : proc) (x y : wave), ¬ FinSet.mem p faultyLC → ¬ FinSet.mem q faultyLC →
  lrExists p x → lrExists q x → lrEdges p x y → lrEdges q x y
invariant [commit_agree] ∀ (p q : proc) (x : wave), ¬ FinSet.mem p faultyLC → ¬ FinSet.mem q faultyLC →
  lrExists p x → lrExists q x → commitWithRef p x = commitWithRef q x
-- the commit sequence of an existing wave: <<x>> without edges, else the max edge's sequence with x appended
invariant [commit_noedge] ∀ (p : proc) (x : wave), ¬ FinSet.mem p faultyLC → lrExists p x →
  (∀ y : wave, ¬ lrEdges p x y) → commitWithRef p x = TSeq.append TSeq.empty x
invariant [commit_max] ∀ (p : proc) (x m : wave), ¬ FinSet.mem p faultyLC → lrExists p x → lrEdges p x m →
  (∀ y : wave, lrEdges p x y → wv y ≤ wv m) → commitWithRef p x = TSeq.append (commitWithRef p m) x
-- the current leader sequence is the commit sequence of the decided wave
invariant [decided_range] ∀ (p : proc), decidedWave p = (0 : Int) ∨ ((1 : Int) ≤ decidedWave p ∧ decidedWave p ≤ w)
invariant [decided_exists] ∀ (p : proc) (x : wave), ¬ FinSet.mem p faultyLC → wv x = decidedWave p → lrExists p x
invariant [decided_current] ∀ (p : proc) (x : wave), ¬ FinSet.mem p faultyLC → wv x = decidedWave p →
  lsCurrent p = commitWithRef p x
invariant [undecided_current] ∀ (p : proc), ¬ FinSet.mem p faultyLC → decidedWave p = (0 : Int) →
  lsCurrent p = TSeq.empty
-- a decided wave's sequence is a prefix of every non-faulty sequence of a wave at least as high
invariant [decided_prefix] ∀ (p q : proc) (x y : wave), ¬ FinSet.mem p faultyLC → ¬ FinSet.mem q faultyLC →
  wv x = decidedWave p → lrExists q y → wv x ≤ wv y → IsPrefix (commitWithRef p x) (commitWithRef q y)
-- if every existing wave in (x, y] has an edge to x, x's sequence is a prefix of y's (the max-edge chain from y meets x)
invariant [chain_prefix] ∀ (q : proc) (x y : wave), ¬ FinSet.mem q faultyLC → lrExists q x → lrExists q y →
  wv x < wv y → (∀ m : wave, lrExists q m → wv x < wv m → wv m ≤ wv y → lrEdges q m x) →
  IsPrefix (commitWithRef q x) (commitWithRef q y)
derive [LeaderConsistency] from [decided_prefix, decided_current, undecided_current, decided_range, decided_exists]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem vset_mem_empty_derived (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
    [proc_inhabited : Inhabited.{1} proc] (procSet : Type) [procSet_dec_eq : DecidableEq.{1} procSet]
    [procSet_inhabited : Inhabited.{1} procSet] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (wave : Type) [wave_dec_eq : DecidableEq.{1} wave]
    [wave_inhabited : Inhabited.{1} wave] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (vertex : Type) [vertex_dec_eq : DecidableEq.{1} vertex]
    [vertex_inhabited : Inhabited.{1} vertex] (vset : Type) [vset_dec_eq : DecidableEq.{1} vset]
    [vset_inhabited : Inhabited.{1} vset] (wseq : Type) [wseq_dec_eq : DecidableEq.{1} wseq]
    [wseq_inhabited : Inhabited.{1} wseq] [ps : TLA.FinSet proc procSet] [vs : TSet vertex vset]
    [vsl : TLA.LawfulTSet vertex vset] [wsq : TLA.TSeq wave wseq] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset wseq __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset wseq __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory proc procSet rnd wave block vertex vset wseq) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs vsl wsq ρ_sub th) →
        (@vset_mem_empty ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs vsl wsq χ χ_rep
          χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  simp [Membership.mem, TSet.empty_contains]

@[veil]
theorem vset_mem_insert_derived (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
    [proc_inhabited : Inhabited.{1} proc] (procSet : Type) [procSet_dec_eq : DecidableEq.{1} procSet]
    [procSet_inhabited : Inhabited.{1} procSet] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (wave : Type) [wave_dec_eq : DecidableEq.{1} wave]
    [wave_inhabited : Inhabited.{1} wave] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (vertex : Type) [vertex_dec_eq : DecidableEq.{1} vertex]
    [vertex_inhabited : Inhabited.{1} vertex] (vset : Type) [vset_dec_eq : DecidableEq.{1} vset]
    [vset_inhabited : Inhabited.{1} vset] (wseq : Type) [wseq_dec_eq : DecidableEq.{1} wseq]
    [wseq_inhabited : Inhabited.{1} wseq] [ps : TLA.FinSet proc procSet] [vs : TSet vertex vset]
    [vsl : TLA.LawfulTSet vertex vset] [wsq : TLA.TSeq wave wseq] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset wseq __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset wseq __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory proc procSet rnd wave block vertex vset wseq) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs vsl wsq ρ_sub th) →
        (@vset_mem_insert ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs vsl wsq χ χ_rep
          χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  simp [Membership.mem]
  by_cases h : x = y <;> simp [h, TSet.contains_insert_self, TSet.contains_insert_other]

@[veil]
theorem LeaderConsistency_derived (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
    [proc_inhabited : Inhabited.{1} proc] (procSet : Type) [procSet_dec_eq : DecidableEq.{1} procSet]
    [procSet_inhabited : Inhabited.{1} procSet] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (wave : Type) [wave_dec_eq : DecidableEq.{1} wave]
    [wave_inhabited : Inhabited.{1} wave] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (vertex : Type) [vertex_dec_eq : DecidableEq.{1} vertex]
    [vertex_inhabited : Inhabited.{1} vertex] (vset : Type) [vset_dec_eq : DecidableEq.{1} vset]
    [vset_inhabited : Inhabited.{1} vset] (wseq : Type) [wseq_dec_eq : DecidableEq.{1} wseq]
    [wseq_inhabited : Inhabited.{1} wseq] [ps : TLA.FinSet proc procSet] [vs : TSet vertex vset]
    [vsl : TLA.LawfulTSet vertex vset] [wsq : TLA.TSeq wave wseq] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset wseq __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset wseq __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory proc procSet rnd wave block vertex vset wseq) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs vsl wsq ρ_sub th) →
        (@decided_prefix ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
            rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
            vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs vsl wsq χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@decided_current ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
              rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
              vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs vsl wsq χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@undecided_current ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd
                rnd_dec_eq rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex
                vertex_dec_eq vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs vsl
                wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@decided_range ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd
                  rnd_dec_eq rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex
                  vertex_dec_eq vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs
                  vsl wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@decided_exists ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd
                    rnd_dec_eq rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex
                    vertex_dec_eq vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs
                    vsl wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@LeaderConsistency ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd
                    rnd_dec_eq rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex
                    vertex_dec_eq vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs
                    vsl wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [decided_prefix, decided_current, undecided_current, decided_range, decided_exists]
  obtain ⟨_, _, _, h_w1, _, _, _, _, _, _, _, hwvb, hwvonto, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlen, hlen0, _⟩ := has
  intro hp hq hle
  rcases h_decided_range p with h0 | ⟨h1, h2⟩
  · rw [h_undecided_current p hp h0, hlen0]
    refine ⟨hlen _, ?_⟩
    intro i hi1 hi2
    omega
  · obtain ⟨y0, hy0⟩ := hwvonto _ h1 h2
    rcases h_decided_range q with h0' | ⟨h1', h2'⟩
    · omega
    · obtain ⟨y, hy⟩ := hwvonto _ h1' h2'
      have hex := h_decided_exists q y hq hy
      rw [h_decided_current p y0 hp hy0, h_decided_current q y hq hy]
      exact h_decided_prefix p q y0 y hp hq hy0 hex (by omega)

@[veil]
theorem approve_unique_derived (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
    [proc_inhabited : Inhabited.{1} proc] (procSet : Type) [procSet_dec_eq : DecidableEq.{1} procSet]
    [procSet_inhabited : Inhabited.{1} procSet] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (wave : Type) [wave_dec_eq : DecidableEq.{1} wave]
    [wave_inhabited : Inhabited.{1} wave] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (vertex : Type) [vertex_dec_eq : DecidableEq.{1} vertex]
    [vertex_inhabited : Inhabited.{1} vertex] (vset : Type) [vset_dec_eq : DecidableEq.{1} vset]
    [vset_inhabited : Inhabited.{1} vset] (wseq : Type) [wseq_dec_eq : DecidableEq.{1} wseq]
    [wseq_inhabited : Inhabited.{1} wseq] [ps : TLA.FinSet proc procSet] [vs : TSet vertex vset]
    [vsl : TLA.LawfulTSet vertex vset] [wsq : TLA.TSeq wave wseq] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset wseq __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset wseq __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory proc procSet rnd wave block vertex vset wseq) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs vsl wsq ρ_sub th) →
        (@dag_own ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
            rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
            vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs vsl wsq χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@own_unique ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
              rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
              vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs vsl wsq χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@own_order ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
                rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
                vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs vsl wsq χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@obs_trans ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
                  rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
                  vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs vsl wsq χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@approve_unique ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd
                  rnd_dec_eq rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex
                  vertex_dec_eq vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs
                  vsl wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [dag_own, own_unique, own_order, obs_trans] (assumptions := [Approves_def, rv_injective])
  intro hs h1 h2 a1 a2 hv1 hv2 hr hsr
  by_contra hne
  have d1 := h_dag_own p r1 s z1 h1 hs
  have d2 := h_dag_own q r2 s z2 h2 hs
  have A1 := (h_Approves_def z1 v1).1 a1
  have A2 := (h_Approves_def z2 v2).1 a2
  rcases lt_trichotomy (th.rv r1) (th.rv r2) with hl | he | hg
  · have o := h_own_order s r1 r2 z1 z2 hs d1 d2 hl
    have o2 := h_obs_trans s r2 s z2 z1 v1 hs d2 o A1.1
    have := A2.2 v1 hv1 hne hr hsr
    rw [o2] at this
    exact absurd this (by decide)
  · have e := h_rv_injective r1 r2 he
    subst e
    have := h_own_unique s r1 z1 z2 hs d1 d2
    subst this
    have := A1.2 v2 hv2 (fun h => hne h.symm) hr.symm hsr.symm
    rw [A2.1] at this
    exact absurd this (by decide)
  · have o := h_own_order s r2 r1 z2 z1 hs d2 d1 hg
    have o2 := h_obs_trans s r1 s z1 z2 v2 hs d1 o A2.1
    have := A1.2 v2 hv2 (fun h => hne h.symm) hr.symm hsr.symm
    rw [o2] at this
    exact absurd this (by decide)

@[veil]
theorem SafetyInv_derived (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
    [proc_inhabited : Inhabited.{1} proc] (procSet : Type) [procSet_dec_eq : DecidableEq.{1} procSet]
    [procSet_inhabited : Inhabited.{1} procSet] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (wave : Type) [wave_dec_eq : DecidableEq.{1} wave]
    [wave_inhabited : Inhabited.{1} wave] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (vertex : Type) [vertex_dec_eq : DecidableEq.{1} vertex]
    [vertex_inhabited : Inhabited.{1} vertex] (vset : Type) [vset_dec_eq : DecidableEq.{1} vset]
    [vset_inhabited : Inhabited.{1} vset] (wseq : Type) [wseq_dec_eq : DecidableEq.{1} wseq]
    [wseq_inhabited : Inhabited.{1} wseq] [ps : TLA.FinSet proc procSet] [vs : TSet vertex vset]
    [vsl : TLA.LawfulTSet vertex vset] [wsq : TLA.TSeq wave wseq] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset wseq __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset wseq __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory proc procSet rnd wave block vertex vset wseq) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs vsl wsq ρ_sub th) →
        (@rat_quorum ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
            rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
            vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs vsl wsq χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@approve_unique ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
              rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
              vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs vsl wsq χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@quorum_inter ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
                rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
                vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs vsl wsq χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@faulty_card ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
                  rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
                  vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs vsl wsq χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@rat_round ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
                    rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex
                    vertex_dec_eq vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps vs
                    vsl wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@rat_source ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd
                      rnd_dec_eq rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex
                      vertex_dec_eq vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq wseq_inhabited ps
                      vs vsl wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@rat_in_VS ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd
                        rnd_dec_eq rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited
                        vertex vertex_dec_eq vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq
                        wseq_inhabited ps vs vsl wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                      (@SafetyInv ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd
                        rnd_dec_eq rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited
                        vertex vertex_dec_eq vertex_inhabited vset vset_dec_eq vset_inhabited wseq wseq_dec_eq
                        wseq_inhabited ps vs vsl wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [rat_quorum, approve_unique, quorum_inter, faulty_card, rat_round, rat_source, rat_in_VS] (assumptions := [Sources_def])
  intro hp hnp hq hnq
  obtain ⟨A, hAV, hAc, hA⟩ := h_rat_quorum p r o hp hnp
  obtain ⟨B, hBV, hBc, hB⟩ := h_rat_quorum q r o hq hnq
  obtain ⟨s, hsA, hsB, hsf⟩ := h_quorum_inter (th.Sources A) (th.Sources B) st.faulty hAc hBc h_faulty_card
  obtain ⟨z1, hz1, hz1s⟩ := (h_Sources_def A s).1 hsA
  obtain ⟨z2, hz2, hz2s⟩ := (h_Sources_def B s).1 hsB
  have a1 := hA z1 hz1
  have a2 := hB z2 hz2
  rw [hz1s] at a1
  rw [hz2s] at a2
  exact h_approve_unique p q s (th.vRound z1) (th.vRound z2) z1 z2 _ _ hsf a1.1 a2.1 a1.2 a2.2
    (h_rat_in_VS p r o hnp) (h_rat_in_VS q r o hnq)
    (by rw [h_rat_round p r o hnp, h_rat_round q r o hnq])
    (by rw [h_rat_source p r o hnp, h_rat_source q r o hnq])

prove_veil_invariant_goals initializer [dag_slot_round, dag_slot_source, dag_in_VS, own_unique, own_order, obs_trans] using wp by
  unveil_named
  all_goals
    obtain ⟨-, -, -, -, hDV, -, -, -, -, -, hinj, -, -, -, -, hDF, -, -, -, hObs, -⟩ := has
    have key : ∀ (r : rnd) (o : proc) (u : vertex) (d : Decidable (th.rv r = 0)), u ∈ (@ite vset (th.rv r = 0) d (TSet.insert (th.DummyVertex o) (TSet.empty : vset)) TSet.empty) → u = th.DummyVertex o ∧ th.rv r = 0 := by
      intro r o u d hu
      by_cases h : th.rv r = 0
      · rw [if_pos h] at hu
        refine ⟨?_, h⟩
        simp [Membership.mem] at hu
        by_cases hy : u = th.DummyVertex o
        · exact hy
        · simp [hy, TSet.contains_insert_self, TSet.contains_insert_other, TSet.empty_contains] at hu
      · rw [if_neg h] at hu
        simp [Membership.mem, TSet.empty_contains] at hu
  case dag_slot_round =>
    intro r o u hu
    obtain ⟨rfl, h0⟩ := key r o u _ hu
    exact hinj _ _ ((hDF o).2.2.1.trans h0.symm)
  case dag_slot_source =>
    intro _ r o u hu
    obtain ⟨rfl, h0⟩ := key r o u _ hu
    exact (hDF o).2.1
  case dag_in_VS =>
    intro _ _ r o u hu
    obtain ⟨rfl, h0⟩ := key r o u _ hu
    exact hDV o
  case own_unique =>
    intro _ _ _ s r a b _ ha hb
    obtain ⟨rfl, h0⟩ := key r s a _ ha
    obtain ⟨rfl, h1⟩ := key r s b _ hb
    rfl
  case own_order =>
    intro _ _ _ _ s r1 r2 a b _ ha hb hlt
    obtain ⟨_, h1⟩ := key r1 s a _ ha
    obtain ⟨_, h2⟩ := key r2 s b _ hb
    omega
  case obs_trans =>
    intro _ _ _ _ _ s r o a b c _ ha hab hbc
    obtain ⟨rfl, h0⟩ := key r o a _ ha
    rcases (hObs _ _).1 hab with h | ⟨hne, _⟩
    · subst h; exact hbc
    · exact absurd (hDF o).2.2.1 hne
end InVeilProofs

#shrink_vc_premises "results/bft/proofs/cordial-miners/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end CordialMiners
