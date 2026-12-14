---------------------------- MODULE LearningSwitchSmt ----------------------------
(* Written for the InVeil port; not part of the upstream model. It is the TLAPS
   side of the SMT comparison (../../smt.toml): the definitions of
   ../learning_switch.tla that the comparison reads, with one change of form.

   tlapm (build 290e5f0) stops with Failure("use instead the class `E_visit.iter_concrete`")
   while loading any module that is EXTENDed and contains a set filter with a
   tuple pattern, {<<a, b, c>> \in S : P}; the comparison's generated modules
   EXTEND the model, so it cannot load learning_switch.tla itself. Here each such
   filter is written with an element variable and projections:

     {<<t,n1,n2>> \in (Node \X Node \X Node) : n1 = n2}
       becomes {e \in Node \X Node \X Node : e[2] = e[3]}           (Init)
     {<<psa,pda,sw1a,da>> \in pending : psa = nondet}
       becomes {e \in pending : e[1] = nondet}                      (Forward)
     {<<px,n1,n2>> \in Node \X Node \X Node : px = ps /\ ...}
       becomes {e \in Node \X Node \X Node : e[1] = ps /\ ...}      (Forward)

   The first and third range over a product of three sets, whose elements are
   triples, so the two forms are equal. The second ranges over pending, whose
   elements are 4-tuples in every state that TypeOK (the comparison's context
   premise) admits, so the two forms are equal there. TLC gives the same
   per-depth state counts for this module and the source on the parity
   instances (../../PORTING_NOTES.md).

   EXTENDS drops TLC and Randomization, which tlapm does not ship and which
   only Symmetry and TypeOKRandom use; neither is part of the comparison. *)
EXTENDS Naturals, FiniteSets

CONSTANT Node

VARIABLE table, pending

NewPacket(ps,pd) ==
    /\ pending' = pending \cup {<<ps,pd,ps,ps>>}
    /\ UNCHANGED table

Forward(ps,pd,sw0,sw1,nondet) ==
    /\ <<ps,pd,sw0,sw1>> \in pending
    /\ pending' =
        {e \in pending : e[1] = nondet} \cup
        {<<ps,pd,sw1,d>> : d \in Node}
    /\ table' = IF ( (ps # sw1) /\ (\A w \in Node : w # sw1 => <<ps,sw1,w>> \notin table) )
                THEN  table \cup
                      {e \in Node \X Node \X Node :
                            /\ e[1] = ps
                            /\ (<<ps,e[2],sw1>> \in table /\ <<ps,sw0,e[3]>> \in table) }
                ELSE table

Next ==
    \/ \E ps,pd \in Node : NewPacket(ps,pd)
    \/ \E ps,pd,sw0,sw1,nondet \in Node : Forward(ps,pd,sw0,sw1,nondet)

Init ==
    /\ table = {e \in Node \X Node \X Node : e[2] = e[3]}
    /\ pending = {}

TypeOK ==
    /\ table \in SUBSET (Node \X Node \X Node)
    /\ pending \in SUBSET (Node \X Node \X Node \X Node)

Safety ==
    /\ \A t,x \in Node : <<t,x,x>> \in table
    /\ \A t,x,y,z \in Node : (<<t,x,y>> \in table /\ <<t,y,z>> \in table) => (<<t,x,z>> \in table)
    /\ \A t,x,y \in Node : (<<t,x,y>> \in table /\ <<t,y,x>> \in table) => (x = y)
    /\ \A t,x,y,z \in Node : (<<t,x,y>> \in table /\ <<t,x,z>> \in table) => (<<t,y,z>> \in table \/ <<t,z,y>> \in table)
================================================================================
