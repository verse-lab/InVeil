import VeilRefinement.Frontend
import VeilRefinement.TLA
import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FinSetOfTSet

/-! Translation of `EventuallySyncBullSharkSpecifcation.tla` (Pranav Ghorpade,
pranavg5526/Reusable-Formal-Verification-of-DAG-based-Consensus
`9e4c9629eb283c7c34b6ffcf7956bc72a3e26e5d`), with the leader-consensus module it instantiates,
`GPCOrderingSpecification.tla` (`INSTANCE GPCOrderingProofs` read as
`INSTANCE GPCOrderingSpecification`), and the properties `DagConsistency`, `LeaderConsistency` and
`LeaderMonotonicity`. The source is in `reference/`; the model follows its repaired copy
`reference/tlc/EventuallySyncBullSharkSpecifcation.tla` (four repairs). The mapping, the repairs and
the encoding decisions are in PORTING_NOTES.md.

* Processes are the sort `proc` (`ProcessorSet == 1..NumProcessors`); `faulty` and the instance's
  `faultyLC` are finite sets of processes (`procSet`, a `TLA.FinSet`).
* Rounds `RoundSet == 0..(2*NumWaves)` are the range of the injective `rv` on the sort `rnd`; waves
  `WaveSet == 1..NumWaves` are the range of the injective `wv` on the sort `wave`.
* Blocks are the sort `block`: `BlockSet` is a relation on it, and the strings "Nil" and "Empty"
  that the source puts in a vertex's block field are the two blocks `NilBlock` and `EmptyBlock`.
* A vertex is a record `[round, source, block, strongedges, weakedges]` whose edges are sets of
  vertices: the record sort `vertex` with the constructor `mkV` and the field reads, and the finite
  sets of vertices `vset` (Veil's `TSet`, with `TLA.LawfulTSet`). The record laws make a vertex its
  content: two vertices with the same round, source, block and edges are one vertex. The sort holds
  the records the source builds: rounds in `RoundSet` and edges at lower rounds (PORTING_NOTES.md).
* `VertexSet` (`UntilRoundVertex(2*NumWaves)`), `Path` and `StrongPath` are `RECURSIVE` in the
  source. They depend on vertex values only, so they are constants on `vertex`, each with its source
  definition as a law (one unfolding, which determines it on the well-founded vertices).
* `broadcastNetwork[p]` for a process `p` is `net p`: `net p q r` is the set of vertices `v` with
  `[sender |-> q, inRound |-> r, vertex |-> v] \in broadcastNetwork[p]`; `broadcastNetwork["History"]`
  is `history` in the same way.
* Sequences (`Seq(BlockSet)`, `Seq(WaveSet)`) are `TLA.TSeq` sorts.
* `leaderReachablity[p][w]` is the record of its two fields `lrExists p w` and `lrEdges p w`;
  `leaderSeq[p]` is `lsCurrent p` and `lsLast p`. -/
veil module BullsharkConcrete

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
-- CONSTANT NumWaves; RoundSet == 0..(2*NumWaves) through `rv`, WaveSet == 1..NumWaves through `wv`.
immutable individual NumWaves : Int
immutable function rv : rnd → Int
immutable function wv : wave → Int
-- The round 2*w-1 of the leader vertex of wave w, read by WaveLeader(p, w).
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
-- VertexSet == UntilRoundVertex(2*NumWaves), and the RECURSIVE Path(u, v) and StrongPath(u, v).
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
assumption [rv_range] ∀ r : rnd, 0 ≤ rv r ∧ rv r ≤ 2 * NumWaves
assumption [rv_onto] ∀ x : Int, 0 ≤ x → x ≤ 2 * NumWaves → ∃ r : rnd, rv r = x
assumption [rv_injective] ∀ r s : rnd, rv r = rv s → r = s
assumption [wv_range] ∀ w : wave, 1 ≤ wv w ∧ wv w ≤ NumWaves
assumption [wv_onto] ∀ x : Int, 1 ≤ x → x ≤ NumWaves → ∃ w : wave, wv w = x
assumption [wv_injective] ∀ w x : wave, wv w = wv x → w = x
assumption [leaderRound_def] ∀ w : wave, rv (leaderRound w) = 2 * wv w - 1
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
-- VertexSet == UntilRoundVertex(2*NumWaves)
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

-- WaveLeader(p, w) == dag[p][2*w-1][ChooseLeader(w)]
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
-- The source reads `\E q \in ProcessorSet\{p}` (l. 347): a process never received its own vertex,
-- so no correct process could commit. The repair drops `\{p}` (PORTING_NOTES.md, third repair).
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
--    /\ blocksToPropose' = [blocksToPropose EXCEPT
--          ![p] = Tail(blocksToPropose[p])]
--    /\ UNCHANGED LeaderConsensus!vars
--    /\ IF round[p]>0 /\ (round[p] % 2) = 0
--       THEN TryCommiting(p, InAddedVertex(p, round[p]), (round[p] \div 2))
--       ELSE UNCHANGED LeaderConsensus!vars
--    /\ UNCHANGED <<buffer, dag, faulty>>
-- The conjunct `UNCHANGED LeaderConsensus!vars` (l. 272) is deleted (PORTING_NOTES.md, fourth
-- repair): it contradicts TryCommiting's UpdateDecidedWaveTn, so the source disables NextRoundTn
-- exactly where a process would decide; the IF already leaves the five variables unchanged on every
-- path but the decision.
-- CreateVertex(p, r) == [round |-> r, source |-> p, block |-> Head(blocksToPropose[p]),
--                        strongedges |-> InAddedVertex(p, r-1), weakedges |-> NoPathVertices(p, r-1)]
-- Broadcast(p, r, v) ==
--    IF broadcastRecord[p][r] = FALSE
--    THEN /\ broadcastRecord' = [broadcastRecord EXCEPT ![p][r] = TRUE]
--         /\ broadcastNetwork' = [q \in ProcessorSet \cup {"History"}
--               |-> broadcastNetwork[q] \cup {[sender |-> p, inRound |-> r, vertex |-> v]}]
--    ELSE UNCHANGED <<broadcastNetwork, broadcastRecord>>
-- TryCommiting(p, Q, w) ==
--    IF Cardinality({u \in Q: WaveLeader(p, w) \in u.edges})> f
--    THEN LeaderConsensus!UpdateDecidedWaveTn(p, w)
--    ELSE UNCHANGED LeaderConsensus!vars
-- `u.edges` in TryCommiting is read as `u.strongedges` (the second repair, PORTING_NOTES.md).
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
-- (its `faulty` is faultyLC). Every read is of the old state: CreateVertex and TryCommiting read dag,
-- which the action does not change, and blocksToPropose and leaderSeq are read before they are written.
-- InAddedVertex(p, r-1) for r = round[p]+1 and TryCommiting's Q are both InAddedVertex(p, round[p]),
-- the set `ia`; `votes` is {u \in Q : WaveLeader(p, w) \in u.strongedges}. A member v of
-- InAddedVertex(p, r) is dag[p][r][v.source], and one of UntilAddedVertex(p, r) is
-- dag[p][v.round][v.source]: the conjuncts `\E q : dag[p][r][q] = x` and `\E k, q : dag[p][k][q] = x`
-- in the choices of `ia`, `votes` and `np`, implied, bound their members for the executable model.
action NextRoundTn (p : proc) {
  require NextDomain p
  require 0 ≤ rv (round p) + 1 ∧ rv (round p) + 1 ≤ 2 * NumWaves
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
  if rv r0 > 0 ∧ rv r0 % 2 = 0 then
    let w : wave :| wv w = rv r0 / 2
    let votes : vset :| ∀ x : vertex, x ∈ votes ↔
      (∃ q : proc, dag p r0 q = x) ∧ InAddedVertex p r0 x ∧ WaveLeader p w ∈ vStrong x
    if (TSet.count votes : Int) > f then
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
-- `v.edges` is read as `v.strongedges` (the second repair, PORTING_NOTES.md). q ranges over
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
--         IF v.round % 2 = 1 /\ v.source = ChooseLeader((v.round \div 2)+1)
--         THEN LeaderConsensus!UpdateWaveTn(p,
--              (v.round \div 2)+1, ReachableWaveLeaders(p, v))
--         ELSE UNCHANGED LeaderConsensus!vars
--       ELSE UNCHANGED LeaderConsensus!vars
--    /\ UNCHANGED <<blocksToPropose, broadcastNetwork, broadcastRecord, buffer, round, faulty>>
-- `v.edges \in InAddedVertex(p, v.round -1)` is read as
-- `v.strongedges \subseteq InAddedVertex(p, v.round -1)` (the second repair, PORTING_NOTES.md); for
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
    if rv (vRound v) % 2 = 1 ∧ ∃ w : wave, wv w = rv (vRound v) / 2 + 1 ∧ vSource v = ChooseLeader w then
      let w : wave :| wv w = rv (vRound v) / 2 + 1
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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end BullsharkConcrete
