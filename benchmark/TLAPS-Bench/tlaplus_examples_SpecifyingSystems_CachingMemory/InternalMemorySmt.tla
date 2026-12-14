---- MODULE InternalMemorySmt ----
EXTENDS InternalMemory_proofDefs

PortReqRd(p) ==
  /\ ctl[p] = "rdy"
  /\ \E req \in [op : {"Rd"}, adr : Adr] :
       /\ Send(p, req, memInt, memInt')
       /\ buf' = [buf EXCEPT ![p] = req]
       /\ ctl' = [ctl EXCEPT ![p] = "busy"]
  /\ UNCHANGED mem

PortReqWr(p) ==
  /\ ctl[p] = "rdy"
  /\ \E req \in [op : {"Wr"}, adr : Adr, val : Val] :
       /\ Send(p, req, memInt, memInt')
       /\ buf' = [buf EXCEPT ![p] = req]
       /\ ctl' = [ctl EXCEPT ![p] = "busy"]
  /\ UNCHANGED mem

PortStateTypes ==
  /\ DOMAIN mem = Adr
  /\ ctl \in [Proc -> {"rdy", "busy", "done"}]
  /\ DOMAIN buf = Proc
====
