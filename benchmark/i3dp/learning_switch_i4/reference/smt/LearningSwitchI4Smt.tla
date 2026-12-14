--------------------------- MODULE LearningSwitchI4Smt ---------------------------
(* Written for the InVeil port; not part of the upstream model. It supplies the
   context premise of the TLAPS side of the SMT comparison (smt.toml): the sorts
   the Veil model gives the state variables, which are the conjuncts of the
   source's TypeOK. It extends learning_switch_i4_tlapm, the source module with
   its tuple-pattern set filters {<<a,b,c>> \in S : P} written as
   {t \in S : LET a == t[1] b == t[2] c == t[3] IN P}: tlapm fails on the
   original form in an extended module (PORTING_NOTES.md, SMT comparison). *)
EXTENDS learning_switch_i4_tlapm, TLAPS

VeilTypes ==
  /\ pending \in SUBSET (Packet \X Node \X Node)
  /\ src \in [Packet -> Node]
  /\ dst \in [Packet -> Node]
  /\ link \in [Node -> Node]
  /\ route_dom \in SUBSET (Node \X Node)
  /\ route_tc \in SUBSET (Node \X Node \X Node)
================================================================================
