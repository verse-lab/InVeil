---- MODULE TenderbakeFrames ----
EXTENDS Tenderbake, TLAPS

THEOREM EventRemovalConflict ==
    ASSUME NEW p, NEW ev, p \in DOMAIN events, ev \in events[p],
        ev.kind = "NewChain", filterEvents(p, level[p]),
        events' = [events EXCEPT ![p] = @ \ {ev}]
    PROVE FALSE
<1>1. ev \in events'[p]
    BY SMTT(3) DEF filterEvents
<1>2. ev \notin events'[p]
    BY SMTT(3)
<1> QED BY <1>1, <1>2

THEOREM NewChainFrame ==
    ASSUME NEW p, NEW ev, p \in DOMAIN events, ev \in events[p],
        ev.kind = "NewChain", HandleNewChain(p, ev.data),
        events' = [events EXCEPT ![p] = @ \ {ev}]
    PROVE UNCHANGED blockchain
<1>1. CASE Len(ev.data[1]) > level[p]
    <2>1. filterEvents(p, level[p]) BY SMTT(3), <1>1 DEF HandleNewChain
    <2> QED BY SMTT(3), <2>1, EventRemovalConflict
<1>2. CASE Len(ev.data[1]) = level[p]
    <2>1. filterEvents(p, level[p]) BY SMTT(3), <1>2 DEF HandleNewChain
    <2> QED BY SMTT(3), <2>1, EventRemovalConflict
<1>3. CASE ~(Len(ev.data[1]) > level[p]) /\ Len(ev.data[1]) # level[p]
    BY SMTT(3), <1>3 DEF HandleNewChain, chain_vars
<1> QED BY ONLY SMTT(3), <1>1, <1>2, <1>3

THEOREM HandleEventFrame ==
    \A p \in DOMAIN events : \A ev \in events[p] :
        (ev.kind \in EventKinds /\ HandleEvent(p, ev)) => UNCHANGED blockchain
<1>1. SUFFICES ASSUME NEW p \in DOMAIN events, NEW ev \in events[p], ev.kind \in EventKinds, HandleEvent(p, ev)
    PROVE UNCHANGED blockchain
    OBVIOUS
<1>2. CASE ev.kind = "NewChain"
    <2>1. /\ HandleNewChain(p, ev.data)
          /\ events' = [events EXCEPT ![p] = @ \ {ev}]
        BY ONLY SMTT(3), <1>1, <1>2 DEF HandleEvent
    <2> QED BY ONLY SMTT(3), <1>1, <1>2, <2>1, NewChainFrame
<1>3. CASE ev.kind = "NewMessage"
    BY ONLY SMTT(3), <1>1, <1>3
    DEF HandleEvent, HandleConsensusMessage, vars_handle_msg, chain_vars
<1>4. CASE ev.kind = "pQC"
    BY ONLY SMTT(3), <1>1, <1>4
    DEF HandleEvent, HandlePQCMessage, vars_handle_msg, chain_vars
<1> QED BY ONLY SMTT(3), <1>1, <1>2, <1>3, <1>4 DEF EventKinds

THEOREM TypedHandlerFrame ==
    TypeOK => \A p \in Procs : \A ev \in events[p] :
        HandleEvent(p, ev) => UNCHANGED blockchain
<1>1. SUFFICES ASSUME TypeOK, NEW p \in Procs, NEW ev \in events[p], HandleEvent(p, ev)
    PROVE UNCHANGED blockchain
    OBVIOUS
<1>2. events \in [Procs -> SUBSET Events] BY ONLY SMTT(3), <1>1 DEF TypeOK
<1>3. p \in DOMAIN events BY ONLY SMTT(3), <1>1, <1>2
<1>4. ev \in Events BY ONLY SMTT(3), <1>1, <1>2
<1>5. ev.kind \in EventKinds BY ONLY SMTT(3), <1>4
    DEF Events, ChainEvents, MessageEvents, PQCEvents, EventKinds
<1> QED BY ONLY SMTT(3), <1>1, <1>3, <1>5, HandleEventFrame

====
