------------------------------ MODULE PbftSmt ------------------------------
(*
 * Not upstream: written for the InVeil port (see ../../PORTING_NOTES.md).
 * Names the source's ASSUMEs, the port's added assumptions, and the facts that
 * the Veil model's sorts give for free, for the TLAPS side of the SMT
 * comparison in ../../smt.toml. It adds nothing about reachable states.
 *)
EXTENDS pbft

\* The source's ASSUMEs, named.
ASSUME SourceAssumes ==
  /\ N = 3*F + 1
  /\ ByzR \subseteq R
  /\ Checkpoints \subseteq SeqNums

\* Not in the source: the Veil model's assumption [ByzR_le_F], and the
\* replicas' integers 0..N-1 ([idx_range], [idx_injective], [N_card]).
ASSUME Added ==
  /\ Cardinality(ByzR) <= F
  /\ R = 0..(N - 1)

\* Sorts of the Veil constants.
ASSUME ConstantSorts ==
  /\ IsFiniteSet(R) /\ IsFiniteSet(ByzR)

\* Sorts of the Veil state: msgs.request is the constant [t : Tstamps], and
\* mlogs[i].reply is never written.
StateSorts ==
  /\ msgs \in Messages
  /\ msgs.request = [t : Tstamps]
  /\ mlogs \in [R -> LoggedMessages]
  /\ \A i \in R : mlogs[i].reply = {}
  /\ views \in [R -> Int]
  /\ states \in [R -> Int]
  /\ sCheckpoint \in [R -> SUBSET CheckpointMessages]
  /\ vChange \in [R -> BOOLEAN]
=============================================================================
