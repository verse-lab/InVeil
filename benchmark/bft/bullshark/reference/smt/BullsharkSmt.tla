------------------------------ MODULE BullsharkSmt ------------------------------
(*
 * Not upstream: written for the InVeil port (see ../../PORTING_NOTES.md).
 * Names the source's ASSUMEs, the port's added assumption and the facts that
 * the Veil model's sorts give for free, for the TLAPS side of the
 * SMT comparison in ../../smt.toml. It
 * extends the repaired copy of the source (../tlc/EventuallySyncBullSharkSpecifcation.tla),
 * the one the port translates. It adds nothing about reachable states.
 *)
EXTENDS BullsharkNoRec

\* The source's ASSUMEs, named together.
ASSUME SourceAssumes ==
  /\ NumProcessors \in Nat \ {0}
  /\ "History" \notin ProcessorSet
  /\ NumWaves \in Nat \ {0}

\* Not in the source: the Veil model's added assumption [Nil_notin_BlockSet].
\* The source's sentinel block "Nil" is not a block that can be proposed.
ASSUME Added ==
  /\ "Nil" \notin BlockSet

\* Sorts of the Veil constants: ChooseLeader maps WaveSet to ProcessorSet (the
\* source's comment on the constant); BlockSet is a set of blocks.
ASSUME ConstantSorts ==
  /\ \A w \in WaveSet : ChooseLeader(w) \in ProcessorSet
  /\ IsFiniteSet(BlockSet)

\* The values of the Veil sort `block`, and records of the sort `vertex` (their
\* edges are typed loosely, as sets of vertices or nil vertices).
Blocks == BlockSet \cup {"Nil", "Empty"}
Vtx == [round : RoundSet, source : ProcessorSet, block : Blocks,
        strongedges : SUBSET (VertexSet \cup NilVertexSet),
        weakedges : SUBSET (VertexSet \cup NilVertexSet)]

\* Sorts of the Veil state.
StateSorts ==
  /\ blocksToPropose \in [ProcessorSet -> Seq(Blocks)]
  /\ broadcastNetwork \in [ProcessorSet \cup {"History"} ->
                           SUBSET [sender : ProcessorSet, inRound : RoundSet, vertex : Vtx]]
  /\ broadcastRecord \in [ProcessorSet -> [RoundSet -> BOOLEAN]]
  /\ buffer \in [ProcessorSet -> SUBSET Vtx]
  /\ dag \in [ProcessorSet -> [RoundSet -> [ProcessorSet -> Vtx]]]
  /\ round \in [ProcessorSet -> RoundSet]
  /\ faulty \in SUBSET ProcessorSet
  /\ commitWithRef \in [ProcessorSet -> [WaveSet -> Seq(WaveSet)]]
  /\ decidedWave \in [ProcessorSet -> Int]
  /\ leaderReachablity \in [ProcessorSet -> [WaveSet -> [exists : BOOLEAN, edges : SUBSET WaveSet]]]
  /\ leaderSeq \in [ProcessorSet -> [current : Seq(WaveSet), last : Seq(WaveSet)]]
  /\ faultyLC \in SUBSET ProcessorSet
=============================================================================
