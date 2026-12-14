------------------------------ MODULE HotStuffSmt ------------------------------
(* Written for the InVeil port; not part of the upstream model. It supplies the
   context premise of the TLAPS side of the SMT comparison (smt.toml): the sorts
   the Veil model gives the state variables. Rounds are Int in Veil, so round and
   max range over Int here, not over Rounds. *)
EXTENDS hotstuff, TLAPS

VeilTypes ==
  /\ round \in [Blocks -> Int]
  /\ parent \in [Blocks -> Blocks]
  /\ votes \in [Blocks -> SUBSET Nodes]
  /\ lock \in [Nodes -> Blocks]
  /\ max \in [Nodes -> Int]
================================================================================
