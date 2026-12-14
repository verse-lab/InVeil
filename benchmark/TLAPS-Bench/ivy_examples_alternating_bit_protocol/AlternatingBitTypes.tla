--------------------------- MODULE AlternatingBitTypes ---------------------------
EXTENDS ivy_examples_alternating_bit_protocolDefs

TypeOK ==
  /\ sender_array \in [Nat -> Value]
  /\ receiver_array \in [Nat -> Value]
  /\ sender_i \in Nat
  /\ sender_gen_i \in Nat
  /\ receiver_i \in Nat
  /\ sender_bit \in BOOLEAN
  /\ receiver_bit \in BOOLEAN
  /\ data_chan \in Seq([value : Value, bit : BOOLEAN])
  /\ ack_chan \in Seq(BOOLEAN)
=============================================================================
