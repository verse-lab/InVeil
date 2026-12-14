---------------------------- MODULE CordialMinersSmt ----------------------------
(*
 * Not upstream: written for the InVeil port (see ../../PORTING_NOTES.md).
 * Names the source's ASSUMEs and the facts that the Veil model's sorts give
 * for free, for the TLAPS side of the SMT comparison in ../../smt.toml. It
 * extends CordialMinersNoRec.tla, the repaired copy of the source
 * (../tlc/CordialMinersSpecification.tla) with RECURSIVE Observes as a
 * constant and its definition as an ASSUME. It adds nothing about reachable
 * states.
 *)
EXTENDS CordialMinersNoRec

\* The source's ASSUMEs, named together.
ASSUME SourceAssumes ==
  /\ n \in Nat \ {0}
  /\ f \in Nat
  /\ 3*f < n
  /\ w \in Nat \ {0}
  /\ \A p \in Proc: DummyVertex(p) \in VertexSet
  /\ VertexSet \in SUBSET([block : Blocks, source : Proc, round : Rounds,
                           parents : SUBSET(VertexSet)])

\* Sorts of the Veil constants: ChooseLeader maps Waves to Proc (Veil's
\* ChooseLeader : wave -> proc); VertexSet and Blocks are finite (Veil's vset
\* and block); the string "Nil" is not a record of VertexSet (Veil's
\* Nil_notin_VertexSet).
ASSUME ConstantSorts ==
  /\ \A x \in Waves : ChooseLeader(x) \in Proc
  /\ IsFiniteSet(VertexSet)
  /\ IsFiniteSet(Blocks)
  /\ "Nil" \notin VertexSet

\* The values of the Veil sort `vertex`: the records of VertexSet and "Nil".
Vtx == VertexSet \cup {"Nil"}

\* Sorts of the Veil state.
StateSorts ==
  /\ dag \in [Proc -> [Rounds -> [Proc -> [vertices : SUBSET Vtx, ratifiedVertex : Vtx]]]]
  /\ faulty \in SUBSET Proc
  /\ commitWithRef \in [Proc -> [Waves -> Seq(Waves)]]
  /\ decidedWave \in [Proc -> Int]
  /\ leaderReachablity \in [Proc -> [Waves -> [exists : BOOLEAN, edges : SUBSET Waves]]]
  /\ leaderSeq \in [Proc -> [current : Seq(Waves), last : Seq(Waves)]]
  /\ faultyLC \in SUBSET Proc
=============================================================================
