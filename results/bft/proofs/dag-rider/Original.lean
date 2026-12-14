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

/-! Translation of `DAGRiderSpecification.tla` (Pranav Ghorpade,
pranavg5526/Reusable-Formal-Verification-of-DAG-based-Consensus
`9e4c9629eb283c7c34b6ffcf7956bc72a3e26e5d`), with the leader-consensus module it instantiates,
`GPCOrderingSpecification.tla` (`INSTANCE GPCOrderingProofs` read as
`INSTANCE GPCOrderingSpecification`), and the properties `DagConsistency`, `LeaderConsistency` and
`LeaderMonotonicity`. The source is in `reference/`; the mapping and the encoding decisions are in
PORTING_NOTES.md.

* Processes are the sort `proc` (`ProcessorSet == 1..NumProcessors`); `faulty` and the instance's
  `faultyLC` are finite sets of processes (`procSet`, a `TLA.FinSet`).
* Rounds `RoundSet == 0..(4*NumWaves)` are the range of the injective `rv` on the sort `rnd`; waves
  `WaveSet == 1..NumWaves` are the range of the injective `wv` on the sort `wave`.
* Blocks are the sort `block`: `BlockSet` is a relation on it, and the strings "Nil" and "Empty"
  that the source puts in a vertex's block field are the two blocks `NilBlock` and `EmptyBlock`.
* A vertex is a record `[round, source, block, strongedges, weakedges]` whose edges are sets of
  vertices: the record sort `vertex` with the constructor `mkV` and the field reads, and the finite
  sets of vertices `vset` (Veil's `TSet`, with `TLA.LawfulTSet`). The record laws make a vertex its
  content: two vertices with the same round, source, block and edges are one vertex. The sort holds
  the records the source builds: rounds in `RoundSet` and edges at lower rounds (PORTING_NOTES.md).
* `VertexSet` (`UntilRoundVertex(4*NumWaves)`), `Path` and `StrongPath` are `RECURSIVE` in the
  source. They depend on vertex values only, so they are constants on `vertex`, each with its source
  definition as a law (one unfolding, which determines it on the well-founded vertices).
* `broadcastNetwork[p]` for a process `p` is `net p`: `net p q r` is the set of vertices `v` with
  `[sender |-> q, inRound |-> r, vertex |-> v] \in broadcastNetwork[p]`; `broadcastNetwork["History"]`
  is `history` in the same way.
* Sequences (`Seq(BlockSet)`, `Seq(WaveSet)`) are `TLA.TSeq` sorts.
* `leaderReachablity[p][w]` is the record of its two fields `lrExists p w` and `lrEdges p w`;
  `leaderSeq[p]` is `lsCurrent p` and `lsLast p`. -/

veil module DagRider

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
type bseq
type wseq
instantiate ps : TLA.FinSet proc procSet
instantiate vs : TSet vertex vset
instantiate vsl : TLA.LawfulTSet vertex vset
instantiate bsq : TLA.TSeq block bseq
instantiate wsq : TLA.TSeq wave wseq
open TLA

-- CONSTANT NumProcessors; ProcessorSet == 1..NumProcessors is the sort `proc`, `AllProcs` as a set.
immutable individual NumProcessors : Int
immutable individual AllProcs : procSet
-- f == (NumProcessors-1) \div 3, given by its two bounds (`f_def`).
immutable individual f : Int
-- CONSTANT NumWaves; RoundSet == 0..(4*NumWaves) through `rv`, WaveSet == 1..NumWaves through `wv`.
immutable individual NumWaves : Int
immutable function rv : rnd → Int
immutable function wv : wave → Int
-- The round 4*w-3 of the leader vertex of wave w, read by WaveLeader(p, w).
immutable function leaderRound : wave → rnd
-- CONSTANT BlockSet; the strings "Nil" and "Empty".
immutable relation BlockSet : block → Bool
immutable individual NilBlock : block
immutable individual EmptyBlock : block
-- CONSTANT ChooseLeader(_), a function from WaveSet to ProcessorSet.
immutable function ChooseLeader : wave → proc

-- Vertex records [round |-> r, source |-> p, block |-> b, strongedges |-> s, weakedges |-> w].
immutable function mkV : rnd → proc → block → vset → vset → vertex
immutable function vRound : vertex → rnd
immutable function vSource : vertex → proc
immutable function vBlock : vertex → block
immutable function vStrong : vertex → vset
immutable function vWeak : vertex → vset
-- VertexSet == UntilRoundVertex(4*NumWaves), and the RECURSIVE Path(u, v) and StrongPath(u, v).
immutable relation VertexSet : vertex → Bool
immutable relation Path : vertex → vertex → Bool
immutable relation StrongPath : vertex → vertex → Bool

-- VARIABLE blocksToPropose
function blocksToPropose : proc → bseq
-- VARIABLE broadcastNetwork: `net p q r` and `history q r` (see the module doc).
function net : proc → proc → rnd → vset
function history : proc → rnd → vset
-- VARIABLE broadcastRecord
relation broadcastRecord : proc → rnd → Bool
-- VARIABLE buffer
function buffer : proc → vset
-- VARIABLE dag: dag[p][r][q] is `dag p r q`.
function dag : proc → rnd → proc → vertex
-- VARIABLE round
function round : proc → rnd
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

-- ASSUME NumProcessorAsm == NumProcessors \in Nat\{0}
assumption [NumProcessorAsm] 1 ≤ NumProcessors
-- ASSUME ProcSetAsm == "History" \notin ProcessorSet: the network's "History" entry is the separate
-- field `history`, so a process is never "History".
-- ASSUME NumWaveAsm == NumWaves \in Nat\{0}
assumption [NumWaveAsm] 1 ≤ NumWaves

-- The encoding. `proc` is ProcessorSet (`AllProcs`, NumProcessors members); f is
-- (NumProcessors-1) \div 3; `rnd` and `wave` index RoundSet and WaveSet one to one.
assumption [AllProcs_all] ∀ p : proc, FinSet.mem p AllProcs
assumption [AllProcs_card] FinSet.card AllProcs = NumProcessors
assumption [f_def] 3 * f + 1 ≤ NumProcessors ∧ NumProcessors ≤ 3 * f + 3
assumption [rv_range] ∀ r : rnd, 0 ≤ rv r ∧ rv r ≤ 4 * NumWaves
assumption [rv_onto] ∀ x : Int, 0 ≤ x → x ≤ 4 * NumWaves → ∃ r : rnd, rv r = x
assumption [rv_injective] ∀ r s : rnd, rv r = rv s → r = s
assumption [wv_range] ∀ w : wave, 1 ≤ wv w ∧ wv w ≤ NumWaves
assumption [wv_onto] ∀ x : Int, 1 ≤ x → x ≤ NumWaves → ∃ w : wave, wv w = x
assumption [wv_injective] ∀ w x : wave, wv w = wv x → w = x
assumption [leaderRound_def] ∀ w : wave, rv (leaderRound w) = 4 * wv w - 3
-- "Nil" and "Empty" are distinct strings.
assumption [NilBlock_EmptyBlock] NilBlock ≠ EmptyBlock
-- Added, not in the source (PORTING_NOTES.md, "Added assumption"): "Nil" \notin BlockSet.
assumption [Nil_notin_BlockSet] ¬ BlockSet NilBlock

-- TLA+ finite sets of processes: extensionality, {}, \cup {x} and Cardinality. Sets of vertices are
-- Veil's `TSet`, whose laws `TSet` and `TLA.LawfulTSet` state.
assumption [procSet_ext] ∀ (a b : procSet), (∀ x : proc, FinSet.mem x a = FinSet.mem x b) → a = b
assumption [procSet_mem_empty] ∀ x : proc, ¬ FinSet.mem x (FinSet.empty : procSet)
assumption [procSet_mem_insert] ∀ (x y : proc) (s : procSet),
  FinSet.mem x (FinSet.insert y s) ↔ x = y ∨ FinSet.mem x s
assumption [procSet_card_nonneg] ∀ s : procSet, 0 ≤ FinSet.card s
assumption [procSet_card_empty] FinSet.card (FinSet.empty : procSet) = 0
assumption [procSet_card_insert] ∀ (x : proc) (s : procSet),
  FinSet.card (FinSet.insert x s) = FinSet.card s + if FinSet.mem x s then 0 else 1
-- TLA+ sequences: <<>>, Len, s[i], Append, Head and Tail.
assumption [bseq_len_nonneg] ∀ s : bseq, 0 ≤ TSeq.len s
assumption [bseq_len_empty] TSeq.len (TSeq.empty : bseq) = 0
assumption [bseq_empty_of_len] ∀ s : bseq, TSeq.len s = 0 → s = TSeq.empty
assumption [bseq_len_append] ∀ (s : bseq) (e : block), TSeq.len (TSeq.append s e) = TSeq.len s + 1
assumption [bseq_nth_append_lt] ∀ (s : bseq) (e : block) (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.append s e) i = TSeq.nth s i
assumption [bseq_nth_append_last] ∀ (s : bseq) (e : block),
  TSeq.nth (TSeq.append s e) (TSeq.len s + 1) = e
assumption [bseq_head] ∀ s : bseq, 0 < TSeq.len s → TSeq.head s = TSeq.nth s 1
assumption [bseq_len_tail] ∀ s : bseq, 0 < TSeq.len s → TSeq.len (TSeq.tail s) = TSeq.len s - 1
assumption [bseq_nth_tail] ∀ (s : bseq) (i : Int), 0 < TSeq.len s → 1 ≤ i → i ≤ TSeq.len s - 1 →
  TSeq.nth (TSeq.tail s) i = TSeq.nth s (i + 1)
assumption [wseq_len_nonneg] ∀ s : wseq, 0 ≤ TSeq.len s
assumption [wseq_len_empty] TSeq.len (TSeq.empty : wseq) = 0
assumption [wseq_len_append] ∀ (s : wseq) (e : wave), TSeq.len (TSeq.append s e) = TSeq.len s + 1
assumption [wseq_nth_append_lt] ∀ (s : wseq) (e : wave) (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.append s e) i = TSeq.nth s i
assumption [wseq_nth_append_last] ∀ (s : wseq) (e : wave),
  TSeq.nth (TSeq.append s e) (TSeq.len s + 1) = e

-- Vertex records. The sort holds the records the source builds, whose edges are at lower rounds
-- (`vertex_edges_lower`); for such fields the reads recover the constructor's arguments, and a
-- vertex is its fields.
assumption [vertex_fields] ∀ (r : rnd) (p : proc) (b : block) (s w : vset),
  (∀ x : vertex, x ∈ s ∨ x ∈ w → rv (vRound x) < rv r) →
    vRound (mkV r p b s w) = r ∧ vSource (mkV r p b s w) = p ∧ vBlock (mkV r p b s w) = b ∧
      vStrong (mkV r p b s w) = s ∧ vWeak (mkV r p b s w) = w
assumption [vertex_eta] ∀ v : vertex, mkV (vRound v) (vSource v) (vBlock v) (vStrong v) (vWeak v) = v
assumption [vertex_edges_lower] ∀ (v x : vertex),
  x ∈ vStrong v ∨ x ∈ vWeak v → rv (vRound x) < rv (vRound v)

-- ZeroRoundVertex(p) == [round |-> 0, source |-> p, block |-> "Empty", strongedges |-> {},
--                        weakedges |-> {}]
-- ZeroRoundVertexSet == {ZeroRoundVertex(p) : p \in ProcessorSet}
-- RECURSIVE UntilRoundVertex(_)
-- UntilRoundVertex(r) ==
--   IF r = 0
--   THEN ZeroRoundVertexSet
--   ELSE UntilRoundVertex(r-1) \cup [round : {r}, source : ProcessorSet, block : BlockSet,
--                                    strongedges : SUBSET(UntilRoundVertex(r-1)),
--                                    weakedges : SUBSET(UntilRoundVertex(r-1))]
-- VertexSet == UntilRoundVertex(4*NumWaves)
-- A vertex of the sort is in VertexSet iff it is a ZeroRoundVertex or it has a round r >= 1, a block in
-- BlockSet and its edges in VertexSet (they are at rounds below r, so in UntilRoundVertex(r-1)).
assumption [VertexSet_def] ∀ v : vertex, VertexSet v ↔
  (rv (vRound v) = 0 ∧ vBlock v = EmptyBlock ∧ vStrong v = TSet.empty ∧ vWeak v = TSet.empty) ∨
  (1 ≤ rv (vRound v) ∧ BlockSet (vBlock v) ∧
    ∀ x : vertex, x ∈ vStrong v ∨ x ∈ vWeak v → VertexSet x)
-- RECURSIVE Path(_, _)
-- Path(u, v) ==
--    IF u = v
--    THEN TRUE
--    ELSE IF u.round = 0
--         THEN FALSE
--         ELSE \E x \in u.weakedges \cup u.strongedges : Path(x, v)
assumption [Path_def] ∀ u v : vertex, Path u v ↔
  u = v ∨ (rv (vRound u) ≠ 0 ∧
    ∃ x : vertex, (x ∈ vWeak u ∨ x ∈ vStrong u) ∧ Path x v)
-- RECURSIVE StrongPath(_, _)
-- StrongPath(u, v) ==
--    IF u = v
--    THEN TRUE
--    ELSE IF u.round = 0
--         THEN FALSE
--         ELSE \E x \in u.strongedges : StrongPath(x, v)
assumption [StrongPath_def] ∀ u v : vertex, StrongPath u v ↔
  u = v ∨ (rv (vRound u) ≠ 0 ∧ ∃ x : vertex, x ∈ vStrong u ∧ StrongPath x v)

-- Init == /\ InitBlocksToPropose /\ InitBroadcastNetwork /\ InitBroadcastRecord /\ InitBuffer
--         /\ InitDag /\ InitRound /\ InitFaulty /\ LeaderConsensus!Init
-- InitBlocksToPropose == blocksToPropose = [p \in ProcessorSet |-> <<>> ]
-- InitBroadcastNetwork == broadcastNetwork = [p \in ProcessorSet \cup {"History"} |-> {}]
-- InitBroadcastRecord == broadcastRecord = [p \in ProcessorSet |->
--    [ r \in RoundSet |-> IF r = 0 THEN TRUE ELSE FALSE ]]
-- InitBuffer == buffer = [p \in ProcessorSet |-> {}]
-- InitDag == dag = [p \in ProcessorSet |-> [r \in RoundSet  |-> [q \in ProcessorSet |->
--    IF r = 0 THEN ZeroRoundVertex(q) ELSE NilVertex(q, r)]]]
-- NilVertex(p, r) == [round |-> r, source |-> p, block |-> "Nil", strongedges |-> {},
--                     weakedges |-> {}]
-- InitRound == round = [p \in ProcessorSet |-> 0]
-- InitFaulty == faulty = {}
-- GPCOrderingSpecification: Init == InitCommitWithRef /\ InitDecidedWave /\ InitLeaderReachability
--                                   /\ InitLeaderSeq /\ InitFaulty
-- InitCommitWithRef == commitWithRef = [p \in ProcessorSet |-> [w \in WaveSet |-> <<>>]]
-- InitDecidedWave == decidedWave = [p \in ProcessorSet |-> 0]
-- InitLeaderReachability == leaderReachablity = [p \in ProcessorSet |->
--    [w \in WaveSet |->[exists |-> FALSE, edges |-> {}]]]
-- InitLeaderSeq == leaderSeq = [p \in ProcessorSet |-> [current |-> <<>>, last |-> <<>>]]
-- InitFaulty == faulty = {} (the instance's faultyLC)
after_init {
  let r0 : rnd :| rv r0 = 0
  blocksToPropose P := TSeq.empty
  net P Q R := TSet.empty
  history Q R := TSet.empty
  broadcastRecord P R := if rv R = 0 then true else false
  buffer P := TSet.empty
  dag P R Q := mkV R Q (if rv R = 0 then EmptyBlock else NilBlock) TSet.empty TSet.empty
  round P := r0
  faulty := FinSet.empty
  commitWithRef P K := TSeq.empty
  decidedWave P := (0 : Int)
  lrExists P K := false
  lrEdges P K X := false
  lsCurrent P := TSeq.empty
  lsLast P := TSeq.empty
  faultyLC := FinSet.empty
}

-- InAddedVertex(p, r) == {v \in VertexSet : v.round = r /\ dag[p][r][v.source] = v}
ghost relation InAddedVertex (p : proc) (r : rnd) (v : vertex) :=
  VertexSet v ∧ vRound v = r ∧ dag p r (vSource v) = v

-- UntilAddedVertex(p, r) == {v \in VertexSet : v.round <= r /\ dag[p][v.round][v.source] = v}
ghost relation UntilAddedVertex (p : proc) (r : rnd) (v : vertex) :=
  VertexSet v ∧ rv (vRound v) ≤ rv r ∧ dag p (vRound v) (vSource v) = v

-- NoPathVertices(p, r) == {v \in UntilAddedVertex(p, r) :
--                          (\A w \in InAddedVertex(p, r) : ~Path(w,v))}
-- A member w of InAddedVertex(p, r) is dag[p][r][w.source]: the conjunct `\E q : dag[p][r][q] = w`,
-- implied, bounds w for the executable model.
ghost relation NoPathVertices (p : proc) (r : rnd) (v : vertex) :=
  UntilAddedVertex p r v ∧ ∀ w : vertex, (∃ q : proc, dag p r q = w) → InAddedVertex p r w → ¬ Path w v

-- WaveLeader(p, w) == dag[p][4*w-3][ChooseLeader(w)]
ghost function WaveLeader (p : proc) (w : wave) : vertex := dag p (leaderRound w) (ChooseLeader w)

-- ReachableWaveLeaders(p, v) == {w \in WaveSet : StrongPath(v, WaveLeader(p, w))}
ghost relation ReachableWaveLeaders (p : proc) (v : vertex) (w : wave) := StrongPath v (WaveLeader p w)

-- SequenceOps: IsPrefix(s,t) == \E u \in Seq(Range(t)) : t = s \o u, that is, s is no longer than t
-- and agrees with t on 1..Len(s) (PORTING_NOTES.md).
ghost relation IsPrefix (s t : wseq) :=
  TSeq.len s ≤ TSeq.len t ∧ ∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i

-- Next ==
--    \E p \in ProcessorSet, r \in RoundSet, v \in VertexSet, b \in BlockSet:
--       \E q \in ProcessorSet:
--          \/ ProposeTn(p, b)
--          \/ NextRoundTn(p)
--          \/ ReceiveVertexTn(p, q, r, v)
--          \/ AddVertexTn(p, v)
--          \/ ProcessFailureTn(p)
--          \/ FaultyBcastTn(p ,v, r)
-- The source reads `\E q \in ProcessorSet\{p}`: a process never received its own vertex, so no
-- honest leader could commit. The repair drops `\{p}` (PORTING_NOTES.md, third repair).
-- One action per disjunct, with the parameters it reads. The quantifiers it does not read are
-- guards: some b \in BlockSet exists (`NextDomain`); q can be p, and RoundSet and VertexSet are
-- never empty (round 0, and the ZeroRoundVertex of p).
ghost relation NextDomain (p : proc) := ∃ b : block, BlockSet b

-- ProposeTn(p, b) ==
--    /\ blocksToPropose' = [blocksToPropose EXCEPT ![p] = Append(blocksToPropose[p], b)]
--    /\ UNCHANGED LeaderConsensus!vars
--    /\ UNCHANGED <<broadcastNetwork, broadcastRecord, buffer, dag, round, faulty>>
action ProposeTn (p : proc) (b : block) {
  require NextDomain p
  require BlockSet b
  blocksToPropose p := TSeq.append (blocksToPropose p) b
}

-- NextRoundTn(p) ==
--    /\ round[p]+1 \in RoundSet
--    /\ Cardinality(InAddedVertex(p, round[p])) > 2*f
--    /\ blocksToPropose[p] # <<>>
--    /\ Broadcast(p, round[p]+1, CreateVertex(p, round[p]+1))
--    /\ round' = [round EXCEPT ![p] = round[p]+1]
--    /\ blocksToPropose' = [blocksToPropose EXCEPT ![p] = Tail(blocksToPropose[p])]
--    /\ IF round[p]>0 /\ (round[p] % 4) = 0
--       THEN ReadyWave(p, (round[p] \div 4))
--       ELSE UNCHANGED LeaderConsensus!vars
--    /\ UNCHANGED <<buffer, dag, faulty>>
-- CreateVertex(p, r) == [round |-> r, source |-> p, block |-> Head(blocksToPropose[p]),
--                        strongedges |-> InAddedVertex(p, r-1), weakedges |-> NoPathVertices(p, r-1)]
-- Broadcast(p, r, v) ==
--    IF broadcastRecord[p][r] = FALSE
--    THEN /\ broadcastRecord' = [broadcastRecord EXCEPT ![p][r] = TRUE]
--         /\ broadcastNetwork' = [q \in ProcessorSet \cup {"History"}
--               |-> broadcastNetwork[q] \cup {[sender |-> p, inRound |-> r, vertex |-> v]}]
--    ELSE UNCHANGED <<broadcastNetwork, broadcastRecord>>
-- ReadyWave(p, w) ==
--    IF ( /\ WaveLeader(p, w) \in VertexSet
--         /\ \E Q \in SUBSET(InAddedVertex(p, 4*w)):
--               /\ Cardinality(Q) > 2*f
--               /\ \A u \in Q : StrongPath(u, WaveLeader(p, w)) )
--    THEN LeaderConsensus!UpdateDecidedWaveTn(p, w)
--    ELSE UNCHANGED LeaderConsensus!vars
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
-- (its `faulty` is faultyLC). Every read is of the old state: CreateVertex and ReadyWave read dag,
-- which the action does not change, and blocksToPropose and leaderSeq are read before they are written.
-- InAddedVertex(p, r-1) for r = round[p]+1 and InAddedVertex(p, 4*w) for 4*w = round[p] are both
-- InAddedVertex(p, round[p]), the set `ia`. A member v of InAddedVertex(p, r) is dag[p][r][v.source],
-- and one of UntilAddedVertex(p, r) is dag[p][v.round][v.source]: the conjuncts `\E q : dag[p][r][q] = x`
-- and `\E k, q : dag[p][k][q] = x` in the choices of `ia` and `np`, implied, bound their members for the
-- executable model.
action NextRoundTn (p : proc) {
  require NextDomain p
  require 0 ≤ rv (round p) + 1 ∧ rv (round p) + 1 ≤ 4 * NumWaves
  let r0 := round p
  let ia : vset :| ∀ x : vertex, x ∈ ia ↔ (∃ q : proc, dag p r0 q = x) ∧ InAddedVertex p r0 x
  require (TSet.count ia : Int) > 2 * f
  require blocksToPropose p ≠ TSeq.empty
  let r1 : rnd :| rv r1 = rv r0 + 1
  let np : vset :| ∀ x : vertex, x ∈ np ↔
    (∃ (k : rnd) (q : proc), dag p k q = x) ∧ NoPathVertices p r0 x
  let cv := mkV r1 p (TSeq.head (blocksToPropose p)) ia np
  if ¬ broadcastRecord p r1 then
    broadcastRecord p r1 := true
    net Q S R := if S = p ∧ R = r1 then TSet.insert cv (net Q S R) else net Q S R
    history S R := if S = p ∧ R = r1 then TSet.insert cv (history S R) else history S R
  round p := r1
  blocksToPropose p := TSeq.tail (blocksToPropose p)
  if rv r0 > 0 ∧ rv r0 % 4 = 0 then
    let w : wave :| wv w = rv r0 / 4
    if VertexSet (WaveLeader p w) ∧
        ∃ Q : vset, (∀ u : vertex, u ∈ Q → u ∈ ia) ∧ (TSet.count Q : Int) > 2 * f ∧
          ∀ u : vertex, u ∈ Q → StrongPath u (WaveLeader p w) then
      require ¬ FinSet.mem p faultyLC →
        (lrExists p w ∧ wv w ≥ decidedWave p ∧ (∀ x : wave, wv x > wv w → ¬ lrExists p x) ∧
          ∀ (q : proc) (x : wave), wv x > wv w ∧ lrExists q x → lrEdges q x w)
      decidedWave p := wv w
      lsLast p := lsCurrent p
      lsCurrent p := commitWithRef p w
}

-- ReceiveVertexTn(p, q, r, v) ==
--    /\ [sender |-> q, inRound |-> r, vertex |-> v] \in broadcastNetwork[p]
--    /\ p \notin faulty => v.source = q
--    /\ p \notin faulty => v.round = r
--    /\ p \notin faulty => Cardinality(v.edges) > 2*f
--    /\ buffer' = [buffer EXCEPT ![p] = buffer[p] \cup {v}]
--    /\ broadcastNetwork' = [broadcastNetwork EXCEPT
--          ![p] = broadcastNetwork[p] \ {[sender |-> q, inRound |-> r, vertex |-> v]}]
--    /\ UNCHANGED LeaderConsensus!vars
--    /\ UNCHANGED <<blocksToPropose, broadcastRecord, dag, round, faulty>>
-- `v.edges` is read as `v.strongedges` (the repair of the source, PORTING_NOTES.md). q ranges over
-- ProcessorSet (repaired: the source's ProcessorSet \ {p}) and v over VertexSet, from Next.
action ReceiveVertexTn (p q : proc) (r : rnd) {
  require NextDomain p
  let v : vertex :| v ∈ net p q r
  require VertexSet v
  require ¬ FinSet.mem p faulty → vSource v = q
  require ¬ FinSet.mem p faulty → vRound v = r
  require ¬ FinSet.mem p faulty → (TSet.count (vStrong v) : Int) > 2 * f
  buffer p := TSet.insert v (buffer p)
  net p q r := TSet.remove v (net p q r)
}

-- AddVertexTn(p, v) ==
--    /\ v \in buffer[p]
--    /\ p \notin faulty => v.round <= round[p]
--    /\ p \notin faulty => dag[p][v.round][v.source] = NilVertex(v.source, v.round)
--    /\ p \notin faulty => v.edges \in InAddedVertex(p, v.round -1)
--    /\ dag'= [dag EXCEPT ![p][v.round][v.source] = v]
--    /\ IF p \notin faulty THEN
--         IF v.round % 4 = 1 /\ v.source = ChooseLeader((v.round \div 4)+1)
--         THEN LeaderConsensus!UpdateWaveTn(p, (v.round \div 4)+1, ReachableWaveLeaders(p, v))
--         ELSE UNCHANGED LeaderConsensus!vars
--       ELSE UNCHANGED LeaderConsensus!vars
--    /\ UNCHANGED <<blocksToPropose, broadcastNetwork, broadcastRecord, buffer, round, faulty>>
-- `v.edges \in InAddedVertex(p, v.round -1)` is read as
-- `v.strongedges \subseteq InAddedVertex(p, v.round -1)` (the repair, PORTING_NOTES.md); for
-- v.round = 0 the set InAddedVertex(p, -1) is empty, and no round of RoundSet is v.round - 1.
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
-- (its `faulty` is faultyLC). E = ReachableWaveLeaders(p, v) reads the old dag; the dag is written
-- last. <<w>> is Append(<<>>, w). max(E) is the greatest wave of the nonempty E (WaveSet is ordered
-- by its integers).
action AddVertexTn (p : proc) {
  require NextDomain p
  let v : vertex :| v ∈ buffer p
  require VertexSet v
  require ¬ FinSet.mem p faulty → rv (vRound v) ≤ rv (round p)
  require ¬ FinSet.mem p faulty →
    dag p (vRound v) (vSource v) = mkV (vRound v) (vSource v) NilBlock TSet.empty TSet.empty
  require ¬ FinSet.mem p faulty → ∀ x : vertex, x ∈ vStrong v →
    ∃ k : rnd, rv k = rv (vRound v) - 1 ∧ InAddedVertex p k x
  if ¬ FinSet.mem p faulty then
    if rv (vRound v) % 4 = 1 ∧ ∃ w : wave, wv w = rv (vRound v) / 4 + 1 ∧ vSource v = ChooseLeader w then
      let w : wave :| wv w = rv (vRound v) / 4 + 1
      require ¬ FinSet.mem p faultyLC →
        (¬ lrExists p w ∧ (∀ x : wave, ReachableWaveLeaders p v x → lrExists p x) ∧
          (∀ x : wave, ReachableWaveLeaders p v x → wv x < wv w) ∧
          (∀ q : proc, lrExists q w → ∀ x : wave, lrEdges q w x ↔ ReachableWaveLeaders p v x) ∧
          ∀ q : proc, decidedWave q ≠ 0 ∧ decidedWave q < wv w →
            ∃ x : wave, wv x = decidedWave q ∧ ReachableWaveLeaders p v x)
      if ∃ x : wave, ReachableWaveLeaders p v x then
        let mx : wave :| ReachableWaveLeaders p v mx ∧
          ∀ y : wave, ReachableWaveLeaders p v y → wv y ≤ wv mx
        commitWithRef p w := TSeq.append (commitWithRef p mx) w
      else
        commitWithRef p w := TSeq.append TSeq.empty w
      lrEdges p w X := ReachableWaveLeaders p v X
      lrExists p w := true
  dag p (vRound v) (vSource v) := v
}

-- ProcessFailureTn(p) ==
--   /\ Cardinality(faulty) < f
--   /\ p \notin faulty
--   /\ faulty' = faulty \cup {p}
--   /\ LeaderConsensus!ProcessFailureTn(p)
--   /\ UNCHANGED <<blocksToPropose, broadcastNetwork, broadcastRecord, buffer, dag, round>>
-- GPCOrderingSpecification:
-- ProcessFailureTn(p) ==
--    /\ Cardinality(faulty) < f
--    /\ p \notin faulty
--    /\ faulty' = faulty \cup {p}
--    /\ UNCHANGED <<commitWithRef, decidedWave, leaderReachablity, leaderSeq>>
-- (its `faulty` is faultyLC).
action ProcessFailureTn (p : proc) {
  require NextDomain p
  require FinSet.card faulty < f
  require ¬ FinSet.mem p faulty
  require FinSet.card faultyLC < f
  require ¬ FinSet.mem p faultyLC
  faulty := FinSet.insert p faulty
  faultyLC := FinSet.insert p faultyLC
}

-- FaultyBcastTn(p ,v, r) ==
--    /\ p \in faulty
--    /\ Broadcast(p, r, v)
--    /\ UNCHANGED LeaderConsensus!vars
--    /\ UNCHANGED <<blocksToPropose, buffer, dag, round, faulty>>
-- v ranges over VertexSet, from Next.
action FaultyBcastTn (p : proc) (r : rnd) {
  require NextDomain p
  require FinSet.mem p faulty
  let v : vertex :| VertexSet v
  if ¬ broadcastRecord p r then
    broadcastRecord p r := true
    net Q S R := if S = p ∧ R = r then TSet.insert v (net Q S R) else net Q S R
    history S R := if S = p ∧ R = r then TSet.insert v (history S R) else history S R
}

-- DagConsistency ==
--    \A p, q \in ProcessorSet, r \in RoundSet, o \in ProcessorSet:
--      (/\ p \notin faulty
--       /\ q \notin faulty
--       /\ r # 0
--       /\ dag[p][r][o] \in VertexSet
--       /\ dag[q][r][o] \in VertexSet ) => dag[p][r][o] = dag[q][r][o]
safety [DagConsistency] ∀ (p q : proc) (r : rnd) (o : proc),
  ¬ FinSet.mem p faulty ∧ ¬ FinSet.mem q faulty ∧ rv r ≠ 0 ∧ VertexSet (dag p r o) ∧
    VertexSet (dag q r o) → dag p r o = dag q r o

-- LeaderConsistency ==
--    \A p, q \in ProcessorSet:
--       p \notin faultyLC /\ q \notin faultyLC /\ decidedWave[p] <= decidedWave[q] =>
--          LeaderConsensus!IsPrefix(leaderSeq[p].current, leaderSeq[q].current)
safety [LeaderConsistency] ∀ (p q : proc),
  ¬ FinSet.mem p faultyLC ∧ ¬ FinSet.mem q faultyLC ∧ decidedWave p ≤ decidedWave q →
    IsPrefix (lsCurrent p) (lsCurrent q)

-- LeaderMonotonicity ==
--    \A p \in ProcessorSet: p \notin faultyLC =>
--       LeaderConsensus!IsPrefix(leaderSeq[p].last, leaderSeq[p].current)
safety [LeaderMonotonicity] ∀ p : proc, ¬ FinSet.mem p faultyLC → IsPrefix (lsLast p) (lsCurrent p)

-- The build's draft invariant
-- ===== Membership laws of vertex sets, for the solver (it does not see TSet's class laws) =====
-- Each holds by the TSet laws alone: derived from [] with a hand proof.
invariant [vset_mem_empty] ∀ X : vertex, ¬ X ∈ (TSet.empty : vset)
invariant [vset_mem_insert] ∀ (X Y : vertex) (S : vset), X ∈ TSet.insert Y S ↔ X = Y ∨ X ∈ S
invariant [vset_mem_remove] ∀ (X Y : vertex) (S : vset), X ∈ TSet.remove Y S ↔ X ≠ Y ∧ X ∈ S

-- ===== DAG part: reliable broadcast bookkeeping (DagConsistency) =====

-- faulty and faultyLC have the same members: ProcessFailureTn inserts into both.
invariant [faulty_iff_faultyLC] ∀ P : proc, FinSet.mem P faulty ↔ FinSet.mem P faultyLC

-- A (sender, round) slot of history is filled only after its broadcast record is set.
invariant [history_recorded] ∀ (Q : proc) (R : rnd) (V : vertex), V ∈ history Q R → broadcastRecord Q R

-- At most one vertex is ever broadcast per (sender, round).
invariant [history_unique] ∀ (Q : proc) (R : rnd) (V1 V2 : vertex),
  V1 ∈ history Q R → V2 ∈ history Q R → V1 = V2

-- Every vertex in transit was broadcast by its sender in its round.
invariant [net_in_history] ∀ (P Q : proc) (R : rnd) (V : vertex), V ∈ net P Q R → V ∈ history Q R

-- A correct process buffers only broadcast vertices, under their own sender and round.
invariant [buffer_in_history] ∀ (P : proc) (V : vertex),
  ¬ FinSet.mem P faulty → V ∈ buffer P → V ∈ history (vSource V) (vRound V)

-- A correct process's DAG holds at nonzero rounds only Nil vertices (outside VertexSet) or broadcast ones.
invariant [dag_in_history] ∀ (P : proc) (R : rnd) (O : proc),
  ¬ FinSet.mem P faulty → rv R ≠ 0 → VertexSet (dag P R O) → dag P R O ∈ history O R

-- ===== Leader part: GPC ordering (LeaderConsistency, LeaderMonotonicity) =====

-- lrEdges p w is written together with lrExists p w.
invariant [lrEdges_src_exists] ∀ (P : proc) (K X : wave), lrEdges P K X → lrExists P K

-- Every edge target exists (UpdateWaveTn condition2).
invariant [lrEdges_tgt_exists] ∀ (P : proc) (K X : wave), lrEdges P K X → lrExists P X

-- Edges point to lower waves (condition3).
invariant [lrEdges_lower] ∀ (P : proc) (K X : wave), lrEdges P K X → wv X < wv K

-- Processes that have a wave's leader agree on its edges (condition4).
invariant [lrEdges_agree] ∀ (P Q : proc) (K X : wave),
  lrExists P K → lrExists Q K → (lrEdges P K X ↔ lrEdges Q K X)

-- commitWithRef p w is <<w>> when w has no edges ...
invariant [cwr_no_edges] ∀ (P : proc) (K : wave),
  lrExists P K → (∀ X : wave, ¬ lrEdges P K X) → commitWithRef P K = TSeq.append TSeq.empty K

-- ... and commitWithRef p (max edges) followed by w otherwise.
invariant [cwr_max_edge] ∀ (P : proc) (K M : wave),
  lrExists P K → lrEdges P K M → (∀ Y : wave, lrEdges P K Y → wv Y ≤ wv M) →
    commitWithRef P K = TSeq.append (commitWithRef P M) K

-- Processes that have a wave's leader agree on its commit sequence.
invariant [cwr_agree] ∀ (P Q : proc) (K : wave),
  lrExists P K → lrExists Q K → commitWithRef P K = commitWithRef Q K

-- A wave that every existing leader of Q above it (up to X) points to has its commit sequence as a
-- prefix of Q's commit sequence at X.
invariant [cwr_prefix] ∀ (P Q : proc) (K X : wave),
  lrExists P K → lrExists Q X → wv K ≤ wv X →
    (∀ Z : wave, lrExists Q Z → wv K < wv Z → wv Z ≤ wv X → lrEdges Q Z K) →
      IsPrefix (commitWithRef P K) (commitWithRef Q X)

-- decidedWave is 0 or a wave number.
invariant [decided_range] ∀ P : proc, decidedWave P = 0 ∨ (1 ≤ decidedWave P ∧ decidedWave P ≤ NumWaves)

-- An undecided correct process has an empty leader sequence.
invariant [undecided_empty] ∀ P : proc,
  ¬ FinSet.mem P faultyLC → decidedWave P = 0 → lsCurrent P = TSeq.empty

-- A decided correct process has its decided wave's leader ...
invariant [decided_exists] ∀ (P : proc) (K : wave),
  ¬ FinSet.mem P faultyLC → wv K = decidedWave P → lrExists P K

-- ... and its leader sequence is that wave's commit sequence.
invariant [decided_current] ∀ (P : proc) (K : wave),
  ¬ FinSet.mem P faultyLC → wv K = decidedWave P → lsCurrent P = commitWithRef P K

-- The decided wave of a correct process is an edge of every existing leader above it
-- (UpdateWaveTn condition5, UpdateDecidedWaveTn condition4).
invariant [decided_in_edges] ∀ (P Q : proc) (K X : wave),
  ¬ FinSet.mem P faultyLC → wv K = decidedWave P → lrExists Q X → wv K < wv X → lrEdges Q X K

-- A correct process's leader sequence is a prefix of every commit sequence at or above its decided wave.
invariant [decided_prefix] ∀ (P Q : proc) (X : wave),
  ¬ FinSet.mem P faultyLC → lrExists Q X → decidedWave P ≤ wv X →
    IsPrefix (lsCurrent P) (commitWithRef Q X)

derive [decided_prefix] from [cwr_prefix, decided_in_edges, decided_exists, decided_current, undecided_empty, decided_range]
derive [LeaderConsistency] from [decided_prefix, decided_range, decided_exists, decided_current, undecided_empty]
derive [DagConsistency] from [dag_in_history, history_unique]
derive [vset_mem_empty] from []
derive [vset_mem_insert] from []
derive [vset_mem_remove] from []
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
    [vset_inhabited : Inhabited.{1} vset] (bseq : Type) [bseq_dec_eq : DecidableEq.{1} bseq]
    [bseq_inhabited : Inhabited.{1} bseq] (wseq : Type) [wseq_dec_eq : DecidableEq.{1} wseq]
    [wseq_inhabited : Inhabited.{1} wseq] [ps : TLA.FinSet proc procSet] [vs : TSet vertex vset]
    [vsl : TLA.LawfulTSet vertex vset] [bsq : TLA.TSeq block bseq] [wsq : TLA.TSeq wave wseq] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset bseq wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset bseq wseq __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset bseq wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset bseq wseq __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory proc procSet rnd wave block vertex vset bseq wseq) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq
          wseq_inhabited ps vs vsl bsq wsq ρ_sub th) →
        (@vset_mem_empty ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq
          wseq_inhabited ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  intro hm
  have := TSet.empty_contains (self := vs) X
  simp_all [Membership.mem]

@[veil]
theorem initializer_history_recorded (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
    [proc_inhabited : Inhabited.{1} proc] (procSet : Type) [procSet_dec_eq : DecidableEq.{1} procSet]
    [procSet_inhabited : Inhabited.{1} procSet] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (wave : Type) [wave_dec_eq : DecidableEq.{1} wave]
    [wave_inhabited : Inhabited.{1} wave] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (vertex : Type) [vertex_dec_eq : DecidableEq.{1} vertex]
    [vertex_inhabited : Inhabited.{1} vertex] (vset : Type) [vset_dec_eq : DecidableEq.{1} vset]
    [vset_inhabited : Inhabited.{1} vset] (bseq : Type) [bseq_dec_eq : DecidableEq.{1} bseq]
    [bseq_inhabited : Inhabited.{1} bseq] (wseq : Type) [wseq_dec_eq : DecidableEq.{1} wseq]
    [wseq_inhabited : Inhabited.{1} wseq] [ps : TLA.FinSet proc procSet] [vs : TSet vertex vset]
    [vsl : TLA.LawfulTSet vertex vset] [bsq : TLA.TSeq block bseq] [wsq : TLA.TSeq wave wseq] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset bseq wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset bseq wseq __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset bseq wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset bseq wseq __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory proc procSet rnd wave block vertex vset bseq wseq) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
        rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
        vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq wseq_inhabited
        ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
        rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
        vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq wseq_inhabited
        ps vs vsl bsq wsq ρ_sub)
      (fun _ _ => True)
      (@history_recorded ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
        rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
        vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq wseq_inhabited
        ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named
  intro h R V hV
  simp [Membership.mem, TSet.empty_contains] at hV

@[veil]
theorem initializer_history_unique (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
    [proc_inhabited : Inhabited.{1} proc] (procSet : Type) [procSet_dec_eq : DecidableEq.{1} procSet]
    [procSet_inhabited : Inhabited.{1} procSet] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (wave : Type) [wave_dec_eq : DecidableEq.{1} wave]
    [wave_inhabited : Inhabited.{1} wave] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (vertex : Type) [vertex_dec_eq : DecidableEq.{1} vertex]
    [vertex_inhabited : Inhabited.{1} vertex] (vset : Type) [vset_dec_eq : DecidableEq.{1} vset]
    [vset_inhabited : Inhabited.{1} vset] (bseq : Type) [bseq_dec_eq : DecidableEq.{1} bseq]
    [bseq_inhabited : Inhabited.{1} bseq] (wseq : Type) [wseq_dec_eq : DecidableEq.{1} wseq]
    [wseq_inhabited : Inhabited.{1} wseq] [ps : TLA.FinSet proc procSet] [vs : TSet vertex vset]
    [vsl : TLA.LawfulTSet vertex vset] [bsq : TLA.TSeq block bseq] [wsq : TLA.TSeq wave wseq] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset bseq wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset bseq wseq __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset bseq wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset bseq wseq __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory proc procSet rnd wave block vertex vset bseq wseq) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
        rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
        vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq wseq_inhabited
        ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
        rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
        vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq wseq_inhabited
        ps vs vsl bsq wsq ρ_sub)
      (fun _ _ => True)
      (@history_unique ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
        rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
        vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq wseq_inhabited
        ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named
  simp [Membership.mem, TSet.empty_contains]

@[veil]
theorem decided_prefix_derived (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
    [proc_inhabited : Inhabited.{1} proc] (procSet : Type) [procSet_dec_eq : DecidableEq.{1} procSet]
    [procSet_inhabited : Inhabited.{1} procSet] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (wave : Type) [wave_dec_eq : DecidableEq.{1} wave]
    [wave_inhabited : Inhabited.{1} wave] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (vertex : Type) [vertex_dec_eq : DecidableEq.{1} vertex]
    [vertex_inhabited : Inhabited.{1} vertex] (vset : Type) [vset_dec_eq : DecidableEq.{1} vset]
    [vset_inhabited : Inhabited.{1} vset] (bseq : Type) [bseq_dec_eq : DecidableEq.{1} bseq]
    [bseq_inhabited : Inhabited.{1} bseq] (wseq : Type) [wseq_dec_eq : DecidableEq.{1} wseq]
    [wseq_inhabited : Inhabited.{1} wseq] [ps : TLA.FinSet proc procSet] [vs : TSet vertex vset]
    [vsl : TLA.LawfulTSet vertex vset] [bsq : TLA.TSeq block bseq] [wsq : TLA.TSeq wave wseq] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset bseq wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset bseq wseq __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset bseq wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset bseq wseq __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory proc procSet rnd wave block vertex vset bseq wseq) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq
          wseq_inhabited ps vs vsl bsq wsq ρ_sub th) →
        (@cwr_prefix ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
            rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
            vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq
            wseq_inhabited ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@decided_in_edges ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
              rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
              vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq
              wseq_inhabited ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@decided_exists ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
                rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
                vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq
                wseq_inhabited ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@decided_current ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd
                  rnd_dec_eq rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex
                  vertex_dec_eq vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq
                  wseq_dec_eq wseq_inhabited ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@undecided_empty ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd
                    rnd_dec_eq rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex
                    vertex_dec_eq vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq
                    wseq_dec_eq wseq_inhabited ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@decided_range ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd
                      rnd_dec_eq rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex
                      vertex_dec_eq vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited
                      wseq wseq_dec_eq wseq_inhabited ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@decided_prefix ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd
                      rnd_dec_eq rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex
                      vertex_dec_eq vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited
                      wseq wseq_dec_eq wseq_inhabited ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [cwr_prefix, decided_in_edges, decided_exists, decided_current, undecided_empty, decided_range]
  obtain ⟨_, _, _, _, _, _, _, _, _, hwonto, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnn, hemp, _⟩ := has
  have key : ∀ (P Q : proc) (X : wave), FinSet.mem P st.faultyLC = false →
    st.lrExists Q X = true →
      st.decidedWave P ≤ th.wv X →
        TSeq.len (st.lsCurrent P) ≤ TSeq.len (st.commitWithRef Q X) ∧
          ∀ (i : ℤ),
            1 ≤ i → i ≤ TSeq.len (st.lsCurrent P) → TSeq.nth (st.lsCurrent P) i = TSeq.nth (st.commitWithRef Q X) i := by
    intro P Q X hP hQ hle
    rcases h_decided_range P with h0 | ⟨h1, h2⟩
    · rw [h_undecided_empty P hP h0, hemp]
      refine ⟨hnn _, ?_⟩
      intro i hi hi2
      omega
    · obtain ⟨K, hK⟩ := hwonto _ h1 h2
      have hcur := h_decided_current P K hP hK
      have hex := h_decided_exists P K hP hK
      rw [hcur]
      apply h_cwr_prefix P Q K X hex hQ (by omega)
      intro Z hZ h3 h4
      exact h_decided_in_edges P Q K Z hP hK hZ h3
  intro hP hQ hle
  exact key _ _ _ hP hQ hle

@[veil]
theorem LeaderConsistency_derived (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
    [proc_inhabited : Inhabited.{1} proc] (procSet : Type) [procSet_dec_eq : DecidableEq.{1} procSet]
    [procSet_inhabited : Inhabited.{1} procSet] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (wave : Type) [wave_dec_eq : DecidableEq.{1} wave]
    [wave_inhabited : Inhabited.{1} wave] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (vertex : Type) [vertex_dec_eq : DecidableEq.{1} vertex]
    [vertex_inhabited : Inhabited.{1} vertex] (vset : Type) [vset_dec_eq : DecidableEq.{1} vset]
    [vset_inhabited : Inhabited.{1} vset] (bseq : Type) [bseq_dec_eq : DecidableEq.{1} bseq]
    [bseq_inhabited : Inhabited.{1} bseq] (wseq : Type) [wseq_dec_eq : DecidableEq.{1} wseq]
    [wseq_inhabited : Inhabited.{1} wseq] [ps : TLA.FinSet proc procSet] [vs : TSet vertex vset]
    [vsl : TLA.LawfulTSet vertex vset] [bsq : TLA.TSeq block bseq] [wsq : TLA.TSeq wave wseq] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset bseq wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset bseq wseq __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset bseq wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset bseq wseq __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory proc procSet rnd wave block vertex vset bseq wseq) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq
          wseq_inhabited ps vs vsl bsq wsq ρ_sub th) →
        (@decided_prefix ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
            rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
            vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq
            wseq_inhabited ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@decided_range ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
              rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
              vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq
              wseq_inhabited ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@decided_exists ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
                rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
                vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq
                wseq_inhabited ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@decided_current ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd
                  rnd_dec_eq rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex
                  vertex_dec_eq vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq
                  wseq_dec_eq wseq_inhabited ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@undecided_empty ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd
                    rnd_dec_eq rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex
                    vertex_dec_eq vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq
                    wseq_dec_eq wseq_inhabited ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@LeaderConsistency ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd
                    rnd_dec_eq rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex
                    vertex_dec_eq vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq
                    wseq_dec_eq wseq_inhabited ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [decided_prefix, decided_range, decided_exists, decided_current, undecided_empty]
  obtain ⟨_, _, _, _, _, _, _, _, _, hwonto, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnn, hemp, _⟩ := has
  have key : ∀ (p q : proc), FinSet.mem p st.faultyLC = false → FinSet.mem q st.faultyLC = false →
      st.decidedWave p ≤ st.decidedWave q →
        TSeq.len (st.lsCurrent p) ≤ TSeq.len (st.lsCurrent q) ∧
          ∀ (i : ℤ), 1 ≤ i → i ≤ TSeq.len (st.lsCurrent p) → TSeq.nth (st.lsCurrent p) i = TSeq.nth (st.lsCurrent q) i := by
    intro p q hp hq hle
    rcases h_decided_range q with h0 | ⟨h1, h2⟩
    · have hp0 : st.decidedWave p = 0 := by
        rcases h_decided_range p with h | ⟨h3, h4⟩ <;> omega
      rw [h_undecided_empty p hp hp0, hemp]
      refine ⟨hnn _, ?_⟩
      intro i hi hi2
      omega
    · obtain ⟨K, hK⟩ := hwonto _ h1 h2
      have hcur := h_decided_current q K hq hK
      have hex := h_decided_exists q K hq hK
      rw [hcur]
      exact h_decided_prefix p q K hp hex (by omega)
  intro hp hq hle
  exact key _ _ hp hq hle

@[veil]
theorem vset_mem_remove_derived (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
    [proc_inhabited : Inhabited.{1} proc] (procSet : Type) [procSet_dec_eq : DecidableEq.{1} procSet]
    [procSet_inhabited : Inhabited.{1} procSet] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (wave : Type) [wave_dec_eq : DecidableEq.{1} wave]
    [wave_inhabited : Inhabited.{1} wave] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (vertex : Type) [vertex_dec_eq : DecidableEq.{1} vertex]
    [vertex_inhabited : Inhabited.{1} vertex] (vset : Type) [vset_dec_eq : DecidableEq.{1} vset]
    [vset_inhabited : Inhabited.{1} vset] (bseq : Type) [bseq_dec_eq : DecidableEq.{1} bseq]
    [bseq_inhabited : Inhabited.{1} bseq] (wseq : Type) [wseq_dec_eq : DecidableEq.{1} wseq]
    [wseq_inhabited : Inhabited.{1} wseq] [ps : TLA.FinSet proc procSet] [vs : TSet vertex vset]
    [vsl : TLA.LawfulTSet vertex vset] [bsq : TLA.TSeq block bseq] [wsq : TLA.TSeq wave wseq] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset bseq wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset bseq wseq __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset bseq wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset bseq wseq __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory proc procSet rnd wave block vertex vset bseq wseq) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq
          wseq_inhabited ps vs vsl bsq wsq ρ_sub th) →
        (@vset_mem_remove ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq
          wseq_inhabited ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  by_cases h : X = Y
  · subst h
    simp [Membership.mem, TSet.contains_remove_self]
  · simp [Membership.mem, TSet.contains_remove_other X Y S h, h]

@[veil]
theorem initializer_dag_in_history (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
    [proc_inhabited : Inhabited.{1} proc] (procSet : Type) [procSet_dec_eq : DecidableEq.{1} procSet]
    [procSet_inhabited : Inhabited.{1} procSet] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (wave : Type) [wave_dec_eq : DecidableEq.{1} wave]
    [wave_inhabited : Inhabited.{1} wave] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (vertex : Type) [vertex_dec_eq : DecidableEq.{1} vertex]
    [vertex_inhabited : Inhabited.{1} vertex] (vset : Type) [vset_dec_eq : DecidableEq.{1} vset]
    [vset_inhabited : Inhabited.{1} vset] (bseq : Type) [bseq_dec_eq : DecidableEq.{1} bseq]
    [bseq_inhabited : Inhabited.{1} bseq] (wseq : Type) [wseq_dec_eq : DecidableEq.{1} wseq]
    [wseq_inhabited : Inhabited.{1} wseq] [ps : TLA.FinSet proc procSet] [vs : TSet vertex vset]
    [vsl : TLA.LawfulTSet vertex vset] [bsq : TLA.TSeq block bseq] [wsq : TLA.TSeq wave wseq] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset bseq wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset bseq wseq __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset bseq wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset bseq wseq __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory proc procSet rnd wave block vertex vset bseq wseq) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
        rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
        vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq wseq_inhabited
        ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
        rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
        vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq wseq_inhabited
        ps vs vsl bsq wsq ρ_sub)
      (fun _ _ => True)
      (@dag_in_history ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
        rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
        vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq wseq_inhabited
        ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named
  intro h0 P R O hP hR hVS
  exfalso
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hNil,
    _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _,
    hF, _, _, hVd, _⟩ := has
  rw [if_neg hR] at hVS
  have hx := hF R O th.NilBlock TSet.empty TSet.empty (by
    intro x hx
    exfalso
    rcases hx with hx | hx <;> simp [Membership.mem, TSet.empty_contains] at hx)
  obtain ⟨h1, _, h3, h4, h5⟩ := hx
  have hv := (hVd _).1 hVS
  rw [h1, h3, h4, h5] at hv
  simp [hR, hNil] at hv

@[veil]
theorem vset_mem_insert_derived (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
    [proc_inhabited : Inhabited.{1} proc] (procSet : Type) [procSet_dec_eq : DecidableEq.{1} procSet]
    [procSet_inhabited : Inhabited.{1} procSet] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (wave : Type) [wave_dec_eq : DecidableEq.{1} wave]
    [wave_inhabited : Inhabited.{1} wave] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (vertex : Type) [vertex_dec_eq : DecidableEq.{1} vertex]
    [vertex_inhabited : Inhabited.{1} vertex] (vset : Type) [vset_dec_eq : DecidableEq.{1} vset]
    [vset_inhabited : Inhabited.{1} vset] (bseq : Type) [bseq_dec_eq : DecidableEq.{1} bseq]
    [bseq_inhabited : Inhabited.{1} bseq] (wseq : Type) [wseq_dec_eq : DecidableEq.{1} wseq]
    [wseq_inhabited : Inhabited.{1} wseq] [ps : TLA.FinSet proc procSet] [vs : TSet vertex vset]
    [vsl : TLA.LawfulTSet vertex vset] [bsq : TLA.TSeq block bseq] [wsq : TLA.TSeq wave wseq] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset bseq wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset bseq wseq __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset bseq wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset bseq wseq __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory proc procSet rnd wave block vertex vset bseq wseq) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq
          wseq_inhabited ps vs vsl bsq wsq ρ_sub th) →
        (@vset_mem_insert ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq
          wseq_inhabited ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  by_cases h : X = Y
  · subst h
    simp [Membership.mem, TSet.contains_insert_self]
  · simp [Membership.mem, TSet.contains_insert_other X Y S h, h]

@[veil]
theorem FaultyBcastTn_history_unique (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
    [proc_inhabited : Inhabited.{1} proc] (procSet : Type) [procSet_dec_eq : DecidableEq.{1} procSet]
    [procSet_inhabited : Inhabited.{1} procSet] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (wave : Type) [wave_dec_eq : DecidableEq.{1} wave]
    [wave_inhabited : Inhabited.{1} wave] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (vertex : Type) [vertex_dec_eq : DecidableEq.{1} vertex]
    [vertex_inhabited : Inhabited.{1} vertex] (vset : Type) [vset_dec_eq : DecidableEq.{1} vset]
    [vset_inhabited : Inhabited.{1} vset] (bseq : Type) [bseq_dec_eq : DecidableEq.{1} bseq]
    [bseq_inhabited : Inhabited.{1} bseq] (wseq : Type) [wseq_dec_eq : DecidableEq.{1} wseq]
    [wseq_inhabited : Inhabited.{1} wseq] [ps : TLA.FinSet proc procSet] [vs : TSet vertex vset]
    [vsl : TLA.LawfulTSet vertex vset] [bsq : TLA.TSeq block bseq] [wsq : TLA.TSeq wave wseq] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset bseq wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset bseq wseq __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset bseq wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset bseq wseq __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory proc procSet rnd wave block vertex vset bseq wseq) ρ]
    [ProposeTn_dec_0 :
      veil_delta% @DagRider.ProposeTn._veil_dec_type_0 proc procSet rnd wave block vertex vset bseq wseq] :
    ∀ (p : proc) (r : rnd),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@FaultyBcastTn.ext ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq
          wseq_inhabited ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub ProposeTn_dec_0 p r)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq
          wseq_inhabited ps vs vsl bsq wsq ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq
          wseq_inhabited ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@history_unique ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq
          wseq_inhabited ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [history_unique, history_recorded, vset_mem_insert]
  intro x _ _ v _
  by_cases hb : st.broadcastRecord p r = true
  · rw [if_pos hb]; exact h_history_unique
  · rw [if_neg hb]
    intro Q R V1 V2 h1 h2
    by_cases hq : Q = p ∧ R = r
    · rw [if_pos hq] at h1 h2
      obtain ⟨rfl, rfl⟩ := hq
      rcases (h_vset_mem_insert _ _ _).1 h1 with e1 | m1
      · rcases (h_vset_mem_insert _ _ _).1 h2 with e2 | m2
        · rw [e1, e2]
        · exact absurd (h_history_recorded _ _ _ m2) hb
      · exact absurd (h_history_recorded _ _ _ m1) hb
    · rw [if_neg hq] at h1 h2
      exact h_history_unique _ _ _ _ h1 h2

@[veil]
theorem FaultyBcastTn_history_recorded (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
    [proc_inhabited : Inhabited.{1} proc] (procSet : Type) [procSet_dec_eq : DecidableEq.{1} procSet]
    [procSet_inhabited : Inhabited.{1} procSet] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (wave : Type) [wave_dec_eq : DecidableEq.{1} wave]
    [wave_inhabited : Inhabited.{1} wave] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (vertex : Type) [vertex_dec_eq : DecidableEq.{1} vertex]
    [vertex_inhabited : Inhabited.{1} vertex] (vset : Type) [vset_dec_eq : DecidableEq.{1} vset]
    [vset_inhabited : Inhabited.{1} vset] (bseq : Type) [bseq_dec_eq : DecidableEq.{1} bseq]
    [bseq_inhabited : Inhabited.{1} bseq] (wseq : Type) [wseq_dec_eq : DecidableEq.{1} wseq]
    [wseq_inhabited : Inhabited.{1} wseq] [ps : TLA.FinSet proc procSet] [vs : TSet vertex vset]
    [vsl : TLA.LawfulTSet vertex vset] [bsq : TLA.TSeq block bseq] [wsq : TLA.TSeq wave wseq] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset bseq wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset bseq wseq __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain proc procSet rnd wave block vertex vset bseq wseq __veil_f)
          (State.Label.toCodomain proc procSet rnd wave block vertex vset bseq wseq __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory proc procSet rnd wave block vertex vset bseq wseq) ρ]
    [ProposeTn_dec_0 :
      veil_delta% @DagRider.ProposeTn._veil_dec_type_0 proc procSet rnd wave block vertex vset bseq wseq] :
    ∀ (p : proc) (r : rnd),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@FaultyBcastTn.ext ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq
          wseq_inhabited ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub ProposeTn_dec_0 p r)
        (@Assumptions ρ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq
          wseq_inhabited ps vs vsl bsq wsq ρ_sub)
        (@Invariants ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq
          wseq_inhabited ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@history_recorded ρ σ proc proc_dec_eq proc_inhabited procSet procSet_dec_eq procSet_inhabited rnd rnd_dec_eq
          rnd_inhabited wave wave_dec_eq wave_inhabited block block_dec_eq block_inhabited vertex vertex_dec_eq
          vertex_inhabited vset vset_dec_eq vset_inhabited bseq bseq_dec_eq bseq_inhabited wseq wseq_dec_eq
          wseq_inhabited ps vs vsl bsq wsq χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [history_recorded, vset_mem_insert]
  intro x _ _ v _
  by_cases hb : st.broadcastRecord p r = true
  · rw [if_pos hb]; exact h_history_recorded
  · rw [if_neg hb]
    intro Q R V hV hne
    by_cases hq : Q = p ∧ R = r
    · exact absurd hq.2.symm (hne hq.1.symm)
    · rw [if_neg hq] at hV
      exact h_history_recorded _ _ _ hV
end InVeilProofs

#shrink_vc_premises "results/bft/proofs/dag-rider/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end DagRider
