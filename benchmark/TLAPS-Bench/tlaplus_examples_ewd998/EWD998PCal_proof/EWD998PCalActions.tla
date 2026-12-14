---- MODULE EWD998PCalActions ----
EXTENDS EWD998PCal_proofDefs

SendPayloadTla(self) ==
  /\ active[self]
  /\ \E to \in Node \ {self}:
    network' = sendMsg(network, to, [type|-> "pl"])
  /\ counter' = [counter EXCEPT ![self] = counter[self] + 1]
  /\ UNCHANGED <<active, color>>

RecvPayloadTla(self) ==
  /\ \E msg \in pendingMsgs(network, self):
    /\ msg.type = "pl"
    /\ counter' = [counter EXCEPT ![self] = counter[self] - 1]
    /\ active' = [active EXCEPT ![self] = TRUE]
    /\ color' = [color EXCEPT ![self] = "black"]
    /\ network' = dropMsg(network, self, msg)

DeactivateTla(self) ==
  /\ active' = [active EXCEPT ![self] = FALSE]
  /\ UNCHANGED <<network, color, counter>>

PassTokenTla(self) ==
  /\ self # Initiator
  /\ \E tok \in pendingMsgs(network, self):
    /\ tok.type = "tok" /\ ~active[self]
    /\ network' = passMsg(network, self, tok, self-1, [type|-> "tok", q |-> tok.q + counter[self], color |-> (IF color[self] = "black" THEN "black" ELSE tok.color)])
    /\ color' = [color EXCEPT ![self] = "white"]
  /\ UNCHANGED <<active, counter>>

InitiateProbeTla(self) ==
  /\ self = Initiator
  /\ \E tok \in pendingMsgs(network, self):
    /\ tok.type = "tok" /\ (color[self] = "black" \/ tok.q + counter[self] # 0 \/ tok.color = "black")
    /\ network' = passMsg(network, self, tok, N-1, [type|-> "tok", q |-> 0, color |-> "white"])
    /\ color' = [color EXCEPT ![self] = "white"]
  /\ UNCHANGED <<active, counter>>
====
