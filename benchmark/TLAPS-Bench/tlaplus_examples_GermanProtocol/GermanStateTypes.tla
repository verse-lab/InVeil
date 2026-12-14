---- MODULE GermanStateTypes ----
EXTENDS GermanControlBenchmarksDefs

TypesOK ==
  /\ curPtr \in NODE \cup {NoNode}
  /\ curCmd \in {"Empty", "ReqS", "ReqE"}
  /\ invSet \subseteq NODE
  /\ shrSet \subseteq NODE
  /\ exGntd \in BOOLEAN
  /\ cache \in [NODE -> {"I", "S", "E"}]
  /\ chan1 \in [NODE -> {"Empty", "ReqS", "ReqE"}]
  /\ chan2 \in [NODE -> {"Empty", "Inv", "GntS", "GntE"}]
  /\ chan3 \in [NODE -> {"Empty", "InvAck"}]
====
