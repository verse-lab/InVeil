---- MODULE InnerFIFOSmt ----
EXTENDS InnerFIFO_proofDefs, Integers

PortStateTypes ==
  /\ in \in [val : Message, rdy : Int, ack : Int]
  /\ out \in [val : Message, rdy : Int, ack : Int]
  /\ q \in Seq(Message)
====
