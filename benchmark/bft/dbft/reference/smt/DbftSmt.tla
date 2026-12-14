------------------------------- MODULE DbftSmt -------------------------------
(*
 * Not upstream: written for the InVeil port (see ../../PORTING_NOTES.md).
 * Names the source's (unnamed) ASSUME, states the port's added assumption and
 * the facts that the Veil model's sorts give for free, and bounds the two
 * view-changing actions by MaxView as the Veil model does, for the TLAPS side
 * of the SMT comparison in ../../smt.toml. It adds nothing about reachable
 * states.
 *)
EXTENDS dbft

\* The source's ASSUME, verbatim and named, except MaxView <= 2, which the port
\* drops (it only bounds TLC's state space; see PORTING_NOTES, "The view bound").
ASSUME SourceAssumes ==
  /\ RM \subseteq Nat
  /\ N >= 4
  /\ 0 \in RM
  /\ RMFault \subseteq RM
  /\ RMDead \subseteq RM
  /\ Cardinality(RMFault) <= F
  /\ Cardinality(RMDead) <= F
  /\ Cardinality(RMFault \cup RMDead) <= F
  /\ MaxView \in Nat

\* Not in the source: the Veil model's [idx_range] with [RM_Nat] and
\* [idx_injective]: the nodes are the indexes 0..N-1.
ASSUME Added == RM = 0..(N - 1)

\* Sorts of the Veil constants: finite sets of nodes.
ASSUME ConstantSorts ==
  /\ IsFiniteSet(RM) /\ IsFiniteSet(RMFault) /\ IsFiniteSet(RMDead)

\* Sorts of the Veil state: a node's view and a message's view are in
\* 0..MaxView (the index sort vw).
StateSorts ==
  /\ rmState \in [RM -> [type : {"initialized", "prepareSent", "commitSent", "cv",
                                 "blockAccepted", "bad", "dead"},
                         view : 0..MaxView]]
  /\ msgs \subseteq [type : {"PrepareRequest", "PrepareResponse", "Commit", "ChangeView"},
                     rm : RM, view : 0..MaxView]

\* The actions that can leave the bound, restricted to it as the Veil model
\* and the TLC harness's constraint MaxViewConstraint do.
RMReceiveChangeViewB(r) == RMReceiveChangeView(r) /\ rmState'[r].view <= MaxView
RMFaultyDoCVB(r) == RMFaultyDoCV(r) /\ rmState'[r].view <= MaxView
=============================================================================
