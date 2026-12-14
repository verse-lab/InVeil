-------------------------- MODULE ConsensusForallSmt --------------------------
(*
 * Not upstream: written for the InVeil port (see ../../PORTING_NOTES.md).
 * States the port's added quorum assumption, and the facts that the Veil
 * model's sorts give for free, for the TLAPS side of the SMT comparison in
 * ../../smt.toml. It adds nothing about reachable states.
 *)
EXTENDS consensus_forall

\* Not in the source, which has no ASSUME: the Veil assumption [QuorumIntersection].
ASSUME QuorumIntersection == \A Q1, Q2 \in Quorum : Q1 \cap Q2 # {}

\* Sorts of the Veil constants: the quorum sort is inhabited, and each of its
\* elements is a set of nodes.
ASSUME ConstantSorts == Quorum # {} /\ Quorum \subseteq SUBSET Node
===============================================================================
