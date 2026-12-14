---- MODULE GermanStateTypes ----
EXTENDS GermanDataDefs

TypesOK ==
  /\ curPtr \in NODE \cup {NoNode}
  /\ curCmd \in {"Empty", "ReqS", "ReqE"}
  /\ invSet \subseteq NODE
  /\ shrSet \subseteq NODE
  /\ exGntd \in BOOLEAN
  /\ cache \in [NODE -> [state : {"I", "S", "E"}, data : DATA \cup {NoData}]]
  /\ chan1 \in [NODE -> [cmd : {"Empty", "ReqS", "ReqE"}, data : DATA \cup {NoData}]]
  /\ chan2 \in [NODE -> [cmd : {"Empty", "Inv", "GntS", "GntE"}, data : DATA \cup {NoData}]]
  /\ chan3 \in [NODE -> [cmd : {"Empty", "InvAck"}, data : DATA \cup {NoData}]]
  /\ memData \in DATA \cup {NoData}
  /\ auxData \in DATA \cup {NoData}
====
