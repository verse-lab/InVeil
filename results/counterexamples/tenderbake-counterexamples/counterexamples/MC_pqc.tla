---- MODULE MC_pqc ----
\* Checks on isValidMessage for Preendorsements messages, on the verbatim Tenderbake.tla.
EXTENDS MC_tb

\* Preendorsements messages waiting in the event set of p that pass the gate of
\* HandleConsensusMessage (same level, same predecessor, round or round + 1) and come from a
\* committee member. These are the messages that reach isValidMessage.
\* (Quantify over events[p] directly: TLC cannot build sets mixing chain and message data.)
IsCand(p, ev) ==
    /\ ev.kind = "NewMessage"
    /\ ev.data.type = "Preendorsements"
    /\ ev.data.level = level[p]
    /\ ev.data.pred = hash(head(p))
    /\ ev.data.round \in { round[p], round[p] + 1 }
    /\ ev.data.from \in COMMITTEE[level[p]]
Outside11(p, msg) == ~(level[p] = 1 /\ msg.round = 1)
QC(msg) == pQC_of_msgs(msg.payload)

\* 1. Sentinel: such a message is reachable outside (1, 1) with a non-empty pQC.
NoCandOutside11 == ~ \E p \in Procs : \E ev \in events[p] : IsCand(p, ev) /\ LET msg == ev.data IN Outside11(p, msg) /\ msg.payload /= {}
\* 1b. Sentinel: such a message is reachable at all.
NoCand == ~ \E p \in Procs : \E ev \in events[p] : IsCand(p, ev)

\* 2. The claim: isValidMessage accepts a Preendorsements message only at (1, 1).
AcceptedOnlyAt11 == \A p \in Procs : \A ev \in events[p] : IsCand(p, ev) => LET msg == ev.data IN isValidMessage(p, msg) => ~Outside11(p, msg)

\* 3. The cause: the pQC carries hash(head(p)), but the check compares with head(p).header.pred.
PQCPredIsHashHead == \A p \in Procs : \A ev \in events[p] : IsCand(p, ev) => LET msg == ev.data IN
    msg.payload /= {} => QC(msg)[3] = hash(head(p))
PQCPredNeverHeaderPred == \A p \in Procs : \A ev \in events[p] : IsCand(p, ev) => LET msg == ev.data IN
    msg.payload /= {} => QC(msg)[3] /= head(p).header.pred

\* 4. With the predecessor fixed to hash(head(p)), is any such message accepted?
FixedValid(p, msg) ==
    isValidPQC(level[p], msg.round, hash(head(p)), Pick(msg.payload).payload, msg.payload)
NoFixedAcceptOutside11 == ~ \E p \in Procs : \E ev \in events[p] : IsCand(p, ev) /\ LET msg == ev.data IN
    Outside11(p, msg) /\ msg.payload /= {} /\ FixedValid(p, msg)

\* 5. Does the pQC carry the round of the message?
PQCRoundIsMsgRound == \A p \in Procs : \A ev \in events[p] : IsCand(p, ev) => LET msg == ev.data IN
    msg.payload /= {} => QC(msg)[2] = msg.round

\* 6. With both the predecessor and the round fixed (the pQC's own round), is any accepted?
FixedBothValid(p, msg) ==
    isValidPQC(level[p], QC(msg)[2], hash(head(p)), Pick(msg.payload).payload, msg.payload)
NoFixedBothAcceptOutside11 == ~ \E p \in Procs : \E ev \in events[p] : IsCand(p, ev) /\ LET msg == ev.data IN
    Outside11(p, msg) /\ msg.payload /= {} /\ FixedBothValid(p, msg)

\* 7. Once accepted, a message is stored in messages[p]: no Preendorsements message is ever stored
\*    outside level 1, round 1.
NeverStoredOutside11 == \A p \in Procs : \A msg \in messages[p] :
    msg.type = "Preendorsements" => (msg.level = 1 /\ msg.round = 1)
\* Sentinel: a Preendorsements message is stored at all (at (1, 1)).
NoneStored == \A p \in Procs : \A msg \in messages[p] : msg.type /= "Preendorsements"
====
