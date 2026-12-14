---- MODULE AlternatingBitSmt ----
EXTENDS AlternatingBit_proofDefs, Integers

PortStateTypes ==
  /\ msgQ \in Seq(Int \X Data)
  /\ ackQ \in Seq(Int)
  /\ sBit \in Int
  /\ sAck \in Int
  /\ rBit \in Int
  /\ sent \in Data
  /\ rcvd \in Data
====
