---- MODULE Elevator_proof ----
EXTENDS Elevator_proofDefs

\* BEGIN AGENT HELPERS
EvDir(a, b) == IF b > a THEN "Up" ELSE "Down"

EvTypeOK ==
    /\ PersonState \in [Person -> [location : Floor \cup Elevator, destination : Floor, waiting : BOOLEAN]]
    /\ ActiveElevatorCalls \subseteq ElevatorCall
    /\ ElevatorState \in [Elevator -> [floor : Floor, direction : Direction \cup {"Stationary"},
                                       doorsOpen : BOOLEAN, buttonsPressed : SUBSET Floor]]

EvButtonOwner ==
    \A e \in Elevator : \A f \in ElevatorState[e].buttonsPressed :
        \E p \in Person : PersonState[p].location = e /\ PersonState[p].destination = f

EvRiderDir ==
    \A p \in Person : \A e \in Elevator :
        (PersonState[p].location = e /\ ElevatorState[e].floor /= PersonState[p].destination) =>
            ElevatorState[e].direction = EvDir(ElevatorState[e].floor, PersonState[p].destination)

EvCallWaiter ==
    \A c \in ActiveElevatorCalls : \E q \in Person :
        /\ PersonState[q].location = c.floor
        /\ PersonState[q].waiting
        /\ EvDir(PersonState[q].location, PersonState[q].destination) = c.direction

EvRiderWaiting ==
    \A p \in Person : PersonState[p].location \in Elevator => PersonState[p].waiting

EvWaiterAway ==
    \A p \in Person : PersonState[p].waiting => PersonState[p].location /= PersonState[p].destination

EvRiderButton ==
    \A p \in Person : \A e \in Elevator : PersonState[p].location = e =>
        \/ PersonState[p].destination \in ElevatorState[e].buttonsPressed
        \/ ElevatorState[e].doorsOpen /\ PersonState[p].destination = ElevatorState[e].floor

EvOpenNoButton ==
    \A e \in Elevator : ElevatorState[e].doorsOpen =>
        ElevatorState[e].floor \notin ElevatorState[e].buttonsPressed

EvOpenNoCall ==
    \A e \in Elevator : ElevatorState[e].doorsOpen =>
        [floor |-> ElevatorState[e].floor, direction |-> ElevatorState[e].direction] \notin ActiveElevatorCalls

EvStatClosed ==
    \A e \in Elevator : ElevatorState[e].direction = "Stationary" => ~ElevatorState[e].doorsOpen

EvStatEmpty ==
    \A e \in Elevator : \A p \in Person :
        ElevatorState[e].direction = "Stationary" => PersonState[p].location /= e

EvInv ==
    /\ EvTypeOK
    /\ EvButtonOwner
    /\ EvRiderDir
    /\ EvCallWaiter
    /\ EvRiderWaiting
    /\ EvWaiterAway
    /\ EvRiderButton
    /\ EvOpenNoButton
    /\ EvOpenNoCall
    /\ EvStatClosed
    /\ EvStatEmpty


LEMMA EvDisj == \A e \in Elevator : e \notin Floor
BY ElevatorFloorDisjoint

LEMMA EvGetDir == \A a, b \in Floor : GetDirection[<<a, b>>] = EvDir(a, b)
BY DEF GetDirection, EvDir

LEMMA EvDirDom == \A a, b : EvDir(a, b) \in Direction
BY DEF EvDir, Direction

LEMMA EvCanServ ==
    \A e \in Elevator, c \in ElevatorCall :
        CanServiceCall[<<e, c>>] <=> (c.floor = ElevatorState[e].floor /\ c.direction = ElevatorState[e].direction)
BY DEF CanServiceCall

LEMMA EvPW ==
    \A f \in Floor, d \in Direction :
        PeopleWaiting[<<f, d>>] =
            {p \in Person : /\ PersonState[p].location = f
                            /\ PersonState[p].waiting
                            /\ GetDirection[<<PersonState[p].location, PersonState[p].destination>>] = d}
BY DEF PeopleWaiting

LEMMA EvOpenEnabled ==
    ASSUME NEW e \in Elevator,
           ~ElevatorState[e].doorsOpen,
           ElevatorState[e].floor \in ElevatorState[e].buttonsPressed
    PROVE  ENABLED OpenElevatorDoors(e)
BY ExpandENABLED, Zenon DEF OpenElevatorDoors

LEMMA EvExitEnabled ==
    ASSUME NEW e \in Elevator,
           ElevatorState[e].doorsOpen,
           NEW q \in Person,
           PersonState[q].location = e,
           PersonState[q].destination = ElevatorState[e].floor
    PROVE  ENABLED ExitElevator(e)
BY ExpandENABLED, Zenon DEF ExitElevator


LEMMA EvInitLemma == Init => EvInv
<1> SUFFICES ASSUME Init PROVE EvInv
    OBVIOUS
<1>1. EvTypeOK
    BY DEF Init, EvTypeOK, Direction
<1>2. \A p \in Person : PersonState[p].location \in Floor /\ ~PersonState[p].waiting
    BY DEF Init
<1>3. \A e \in Elevator : ElevatorState[e].buttonsPressed = {} /\ ~ElevatorState[e].doorsOpen
    BY DEF Init
<1>4. ActiveElevatorCalls = {}
    BY DEF Init
<1>5. \A p \in Person, e \in Elevator : PersonState[p].location /= e
    BY <1>2, EvDisj
<1> QED
    BY <1>1, <1>2, <1>3, <1>4, <1>5, EvDisj
    DEF EvInv, EvButtonOwner, EvRiderDir, EvCallWaiter, EvRiderWaiting, EvWaiterAway,
        EvRiderButton, EvOpenNoButton, EvOpenNoCall, EvStatClosed, EvStatEmpty

LEMMA EvStutterLemma ==
    ASSUME EvInv, UNCHANGED Vars
    PROVE  EvInv'
<1>1. /\ PersonState' = PersonState
      /\ ActiveElevatorCalls' = ActiveElevatorCalls
      /\ ElevatorState' = ElevatorState
    BY DEF Vars
<1> QED
    BY <1>1
    DEF EvInv, EvTypeOK, EvButtonOwner, EvRiderDir, EvCallWaiter, EvRiderWaiting, EvWaiterAway,
        EvRiderButton, EvOpenNoButton, EvOpenNoCall, EvStatClosed, EvStatEmpty

LEMMA EvPickLemma ==
    ASSUME EvInv, NEW p \in Person, PickNewDestination(p)
    PROVE  EvInv'
<1>1. PICK f \in Floor : PersonState' = [PersonState EXCEPT ![p] = [@ EXCEPT !.destination = f]]
    BY DEF PickNewDestination
<1>2. /\ ~PersonState[p].waiting
      /\ PersonState[p].location \in Floor
      /\ ActiveElevatorCalls' = ActiveElevatorCalls
      /\ ElevatorState' = ElevatorState
    BY DEF PickNewDestination
<1>3. /\ \A q \in Person : q /= p => PersonState'[q] = PersonState[q]
      /\ PersonState'[p].location = PersonState[p].location
      /\ PersonState'[p].waiting = PersonState[p].waiting
      /\ PersonState'[p].destination = f
      /\ PersonState' \in [Person -> [location : Floor \cup Elevator, destination : Floor, waiting : BOOLEAN]]
    BY <1>1 DEF EvInv, EvTypeOK
<1>4. \A e \in Elevator : PersonState[p].location /= e
    BY <1>2, EvDisj
<1>5. EvTypeOK'
    BY <1>2, <1>3 DEF EvInv, EvTypeOK
<1>6. EvButtonOwner'
    BY <1>2, <1>3, <1>4 DEF EvInv, EvButtonOwner
<1>7. EvRiderDir'
    BY <1>2, <1>3, <1>4 DEF EvInv, EvRiderDir
<1>8. EvCallWaiter'
    BY <1>2, <1>3 DEF EvInv, EvCallWaiter
<1>9. EvRiderWaiting'
    BY <1>2, <1>3, EvDisj DEF EvInv, EvRiderWaiting
<1>10. EvWaiterAway'
    BY <1>2, <1>3 DEF EvInv, EvWaiterAway
<1>11. EvRiderButton'
    BY <1>2, <1>3, <1>4 DEF EvInv, EvRiderButton
<1>12. EvOpenNoButton'
    BY <1>2 DEF EvInv, EvOpenNoButton
<1>13. EvOpenNoCall'
    BY <1>2 DEF EvInv, EvOpenNoCall
<1>14. EvStatClosed'
    BY <1>2 DEF EvInv, EvStatClosed
<1>15. EvStatEmpty'
    BY <1>2, <1>3, <1>4 DEF EvInv, EvStatEmpty
<1> QED
    BY <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15 DEF EvInv

LEMMA EvCallLemma ==
    ASSUME EvInv, NEW p \in Person, CallElevator(p)
    PROVE  EvInv'
<1> DEFINE evLoc == PersonState[p].location
           evDst == PersonState[p].destination
           evCall == [floor |-> evLoc, direction |-> EvDir(evLoc, evDst)]
           evServed == \E e \in Elevator : /\ evCall.floor = ElevatorState[e].floor
                                           /\ evCall.direction = ElevatorState[e].direction
                                           /\ ElevatorState[e].doorsOpen
<1>1. /\ ~PersonState[p].waiting
      /\ evLoc /= evDst
      /\ PersonState' = [PersonState EXCEPT ![p] = [@ EXCEPT !.waiting = TRUE]]
      /\ ElevatorState' = ElevatorState
    BY DEF CallElevator
<1>2. evLoc \in Floor /\ evDst \in Floor
    BY <1>1 DEF EvInv, EvTypeOK, EvRiderWaiting
<1>3. evCall \in ElevatorCall
    BY <1>2, EvDirDom DEF ElevatorCall
<1>4. ActiveElevatorCalls' = IF evServed THEN ActiveElevatorCalls ELSE ActiveElevatorCalls \cup {evCall}
    <2>1. [floor |-> PersonState[p].location,
           direction |-> GetDirection[<<PersonState[p].location, PersonState[p].destination>>]] = evCall
        BY <1>2, EvGetDir
    <2>2. \A e \in Elevator : CanServiceCall[<<e, evCall>>] <=>
                                (evCall.floor = ElevatorState[e].floor /\ evCall.direction = ElevatorState[e].direction)
        BY <1>3, EvCanServ
    <2> QED
        BY <2>1, <2>2 DEF CallElevator
<1>5. /\ \A q \in Person : q /= p => PersonState'[q] = PersonState[q]
      /\ PersonState'[p].location = evLoc
      /\ PersonState'[p].destination = evDst
      /\ PersonState'[p].waiting = TRUE
      /\ PersonState' \in [Person -> [location : Floor \cup Elevator, destination : Floor, waiting : BOOLEAN]]
    BY <1>1 DEF EvInv, EvTypeOK
<1>6. \A q \in Person : /\ PersonState'[q].location = PersonState[q].location
                        /\ PersonState'[q].destination = PersonState[q].destination
    BY <1>5
<1>7. ActiveElevatorCalls' \subseteq ActiveElevatorCalls \cup {evCall}
    BY <1>4
<1>8. EvTypeOK'
    BY <1>1, <1>3, <1>5, <1>7 DEF EvInv, EvTypeOK
<1>9. EvButtonOwner'
    BY <1>1, <1>6 DEF EvInv, EvButtonOwner
<1>10. EvRiderDir'
    BY <1>1, <1>6 DEF EvInv, EvRiderDir
<1>11. EvCallWaiter'
    <2> SUFFICES ASSUME NEW c \in ActiveElevatorCalls'
                 PROVE  \E q \in Person : /\ PersonState'[q].location = c.floor
                                          /\ PersonState'[q].waiting
                                          /\ EvDir(PersonState'[q].location, PersonState'[q].destination) = c.direction
        BY DEF EvCallWaiter
    <2>1. CASE c \in ActiveElevatorCalls
        <3>1. PICK w \in Person : /\ PersonState[w].location = c.floor
                                  /\ PersonState[w].waiting
                                  /\ EvDir(PersonState[w].location, PersonState[w].destination) = c.direction
            BY <2>1 DEF EvInv, EvCallWaiter
        <3>2. PersonState'[w].waiting
            BY <3>1, <1>5
        <3> QED
            BY <3>1, <3>2, <1>6
    <2>2. CASE c = evCall
        BY <2>2, <1>5
    <2> QED
        BY <2>1, <2>2, <1>7
<1>12. EvRiderWaiting'
    BY <1>5, <1>6 DEF EvInv, EvRiderWaiting
<1>13. EvWaiterAway'
    BY <1>1, <1>5, <1>6 DEF EvInv, EvWaiterAway
<1>14. EvRiderButton'
    BY <1>1, <1>6 DEF EvInv, EvRiderButton
<1>15. EvOpenNoButton'
    BY <1>1 DEF EvInv, EvOpenNoButton
<1>16. EvOpenNoCall'
    <2> SUFFICES ASSUME NEW e \in Elevator, ElevatorState[e].doorsOpen
                 PROVE  [floor |-> ElevatorState[e].floor, direction |-> ElevatorState[e].direction]
                            \notin ActiveElevatorCalls'
        BY <1>1 DEF EvOpenNoCall
    <2>1. [floor |-> ElevatorState[e].floor, direction |-> ElevatorState[e].direction]
              \notin ActiveElevatorCalls
        BY DEF EvInv, EvOpenNoCall
    <2>2. CASE evServed
        BY <2>1, <2>2, <1>4
    <2>3. CASE ~evServed
        <3>1. [floor |-> ElevatorState[e].floor, direction |-> ElevatorState[e].direction] /= evCall
            BY <2>3
        <3> QED
            BY <3>1, <2>1, <2>3, <1>4
    <2> QED
        BY <2>2, <2>3
<1>17. EvStatClosed'
    BY <1>1 DEF EvInv, EvStatClosed
<1>18. EvStatEmpty'
    BY <1>1, <1>6 DEF EvInv, EvStatEmpty
<1> QED
    BY <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18 DEF EvInv

LEMMA EvOpenLemma ==
    ASSUME EvInv, NEW e \in Elevator, OpenElevatorDoors(e)
    PROVE  EvInv'
<1> DEFINE evF == ElevatorState[e].floor
           evRec == [floor |-> ElevatorState[e].floor, direction |-> ElevatorState[e].direction]
<1>1. /\ ~ElevatorState[e].doorsOpen
      /\ \/ \E c \in ActiveElevatorCalls : CanServiceCall[<<e, c>>]
         \/ evF \in ElevatorState[e].buttonsPressed
      /\ ElevatorState' = [ElevatorState EXCEPT ![e] = [@ EXCEPT !.doorsOpen = TRUE, !.buttonsPressed = @ \ {evF}]]
      /\ ActiveElevatorCalls' = ActiveElevatorCalls \ {evRec}
      /\ PersonState' = PersonState
    BY DEF OpenElevatorDoors
<1>2. ElevatorState[e].direction /= "Stationary"
    <2> SUFFICES ASSUME ElevatorState[e].direction = "Stationary" PROVE FALSE
        OBVIOUS
    <2>1. ~\E c \in ActiveElevatorCalls : CanServiceCall[<<e, c>>]
        BY EvCanServ DEF EvInv, EvTypeOK, ElevatorCall, Direction
    <2>2. evF \notin ElevatorState[e].buttonsPressed
        BY DEF EvInv, EvButtonOwner, EvStatEmpty
    <2> QED
        BY <1>1, <2>1, <2>2
<1>3. /\ ElevatorState'[e].floor = ElevatorState[e].floor
      /\ ElevatorState'[e].direction = ElevatorState[e].direction
      /\ ElevatorState'[e].doorsOpen = TRUE
      /\ ElevatorState'[e].buttonsPressed = ElevatorState[e].buttonsPressed \ {evF}
      /\ \A e2 \in Elevator : e2 /= e => ElevatorState'[e2] = ElevatorState[e2]
      /\ ElevatorState' \in [Elevator -> [floor : Floor, direction : Direction \cup {"Stationary"},
                                          doorsOpen : BOOLEAN, buttonsPressed : SUBSET Floor]]
    BY <1>1 DEF EvInv, EvTypeOK
<1>4. EvTypeOK'
    BY <1>1, <1>3 DEF EvInv, EvTypeOK
<1>5. EvButtonOwner'
    BY <1>1, <1>3 DEF EvInv, EvButtonOwner
<1>6. EvRiderDir'
    BY <1>1, <1>3 DEF EvInv, EvRiderDir
<1>7. EvCallWaiter'
    BY <1>1 DEF EvInv, EvCallWaiter
<1>8. EvRiderWaiting'
    BY <1>1 DEF EvInv, EvRiderWaiting
<1>9. EvWaiterAway'
    BY <1>1 DEF EvInv, EvWaiterAway
<1>10. EvRiderButton'
    BY <1>1, <1>3 DEF EvInv, EvRiderButton
<1>11. EvOpenNoButton'
    BY <1>1, <1>3 DEF EvInv, EvOpenNoButton
<1>12. EvOpenNoCall'
    BY <1>1, <1>3 DEF EvInv, EvOpenNoCall
<1>13. EvStatClosed'
    BY <1>1, <1>2, <1>3 DEF EvInv, EvStatClosed
<1>14. EvStatEmpty'
    BY <1>1, <1>3 DEF EvInv, EvStatEmpty
<1> QED
    BY <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14 DEF EvInv

LEMMA EvEnterLemma ==
    ASSUME EvInv, NEW e \in Elevator, EnterElevator(e)
    PROVE  EvInv'
<1> DEFINE evF == ElevatorState[e].floor
           evD == ElevatorState[e].direction
           evG == {q \in Person : /\ PersonState[q].location = evF
                                  /\ PersonState[q].waiting
                                  /\ EvDir(PersonState[q].location, PersonState[q].destination) = evD}
           evDests == {PersonState[q].destination : q \in evG}
<1>1. /\ evD \in Direction
      /\ evF \in Floor
      /\ ElevatorState[e].doorsOpen
    BY DEF EnterElevator, EvInv, EvTypeOK, Direction
<1>2. PeopleWaiting[<<evF, evD>>] = evG
    <2>1. \A q \in Person : PersonState[q].location = evF =>
              GetDirection[<<PersonState[q].location, PersonState[q].destination>>] =
                  EvDir(PersonState[q].location, PersonState[q].destination)
        BY <1>1, EvGetDir DEF EvInv, EvTypeOK
    <2> QED
        BY <1>1, <2>1, EvPW
<1>3. /\ evG /= {}
      /\ PersonState' = [q \in Person |-> IF q \in evG THEN [PersonState[q] EXCEPT !.location = e]
                                                       ELSE PersonState[q]]
      /\ ElevatorState' = [ElevatorState EXCEPT ![e] = [@ EXCEPT !.buttonsPressed = @ \cup evDests]]
      /\ ActiveElevatorCalls' = ActiveElevatorCalls
    BY <1>2 DEF EnterElevator
<1>4. \A q \in evG : /\ PersonState[q].location = evF
                     /\ PersonState[q].waiting
                     /\ PersonState[q].destination /= evF
                     /\ EvDir(evF, PersonState[q].destination) = evD
    BY DEF EvInv, EvWaiterAway
<1>5. /\ \A q \in Person : q \notin evG => PersonState'[q] = PersonState[q]
      /\ \A q \in evG : /\ PersonState'[q].location = e
                        /\ PersonState'[q].destination = PersonState[q].destination
                        /\ PersonState'[q].waiting = PersonState[q].waiting
      /\ PersonState' \in [Person -> [location : Floor \cup Elevator, destination : Floor, waiting : BOOLEAN]]
    BY <1>3 DEF EvInv, EvTypeOK
<1>6. /\ ElevatorState'[e].floor = evF
      /\ ElevatorState'[e].direction = evD
      /\ ElevatorState'[e].doorsOpen = ElevatorState[e].doorsOpen
      /\ ElevatorState'[e].buttonsPressed = ElevatorState[e].buttonsPressed \cup evDests
      /\ \A e2 \in Elevator : e2 /= e => ElevatorState'[e2] = ElevatorState[e2]
    BY <1>3 DEF EvInv, EvTypeOK
<1>7. evDests \subseteq Floor
    BY DEF EvInv, EvTypeOK
<1>8. \A q \in Person, e2 \in Elevator : PersonState[q].location = e2 => q \notin evG
    BY <1>1, <1>4, EvDisj
<1>9. EvTypeOK'
    <2>1. ElevatorState' \in [Elevator -> [floor : Floor, direction : Direction \cup {"Stationary"},
                                           doorsOpen : BOOLEAN, buttonsPressed : SUBSET Floor]]
        BY <1>3, <1>7 DEF EvInv, EvTypeOK
    <2> QED
        BY <2>1, <1>3, <1>5 DEF EvInv, EvTypeOK
<1>10. EvButtonOwner'
    <2> SUFFICES ASSUME NEW e2 \in Elevator, NEW b \in ElevatorState'[e2].buttonsPressed
                 PROVE  \E q \in Person : PersonState'[q].location = e2 /\ PersonState'[q].destination = b
        BY DEF EvButtonOwner
    <2>1. CASE e2 = e /\ b \in evDests
        <3>1. PICK q \in evG : PersonState[q].destination = b
            BY <2>1
        <3> QED
            BY <3>1, <2>1, <1>5
    <2>2. CASE b \in ElevatorState[e2].buttonsPressed
        <3>1. PICK q \in Person : PersonState[q].location = e2 /\ PersonState[q].destination = b
            BY <2>2 DEF EvInv, EvButtonOwner
        <3> QED
            BY <3>1, <1>5, <1>8
    <2> QED
        BY <2>1, <2>2, <1>6
<1>11. EvRiderDir'
    <2> SUFFICES ASSUME NEW q \in Person, NEW e2 \in Elevator,
                        PersonState'[q].location = e2,
                        ElevatorState'[e2].floor /= PersonState'[q].destination
                 PROVE  ElevatorState'[e2].direction = EvDir(ElevatorState'[e2].floor, PersonState'[q].destination)
        BY DEF EvRiderDir
    <2>1. CASE q \in evG
        <3>1. e2 = e
            BY <2>1, <1>5
        <3> QED
            BY <3>1, <2>1, <1>4, <1>5, <1>6
    <2>2. CASE q \notin evG
        <3>1. PersonState'[q] = PersonState[q]
            BY <2>2, <1>5
        <3>2. CASE e2 = e
            BY <3>1, <3>2, <1>6 DEF EvInv, EvRiderDir
        <3>3. CASE e2 /= e
            BY <3>1, <3>3, <1>6 DEF EvInv, EvRiderDir
        <3> QED
            BY <3>2, <3>3
    <2> QED
        BY <2>1, <2>2
<1>12. EvCallWaiter'
    <2> SUFFICES ASSUME NEW c \in ActiveElevatorCalls'
                 PROVE  \E q \in Person : /\ PersonState'[q].location = c.floor
                                          /\ PersonState'[q].waiting
                                          /\ EvDir(PersonState'[q].location, PersonState'[q].destination) = c.direction
        BY DEF EvCallWaiter
    <2>1. c \in ActiveElevatorCalls
        BY <1>3
    <2>2. PICK w \in Person : /\ PersonState[w].location = c.floor
                              /\ PersonState[w].waiting
                              /\ EvDir(PersonState[w].location, PersonState[w].destination) = c.direction
        BY <2>1 DEF EvInv, EvCallWaiter
    <2>3. w \notin evG
        <3> SUFFICES ASSUME w \in evG PROVE FALSE
            OBVIOUS
        <3>1. c.floor = evF /\ c.direction = evD
            BY <2>2, <1>4
        <3>2. c = [floor |-> evF, direction |-> evD]
            BY <3>1, <2>1 DEF EvInv, EvTypeOK, ElevatorCall
        <3> QED
            BY <3>2, <2>1, <1>1 DEF EvInv, EvOpenNoCall
    <2> QED
        BY <2>2, <2>3, <1>5
<1>13. EvRiderWaiting'
    <2> SUFFICES ASSUME NEW q \in Person, PersonState'[q].location \in Elevator
                 PROVE  PersonState'[q].waiting
        BY DEF EvRiderWaiting
    <2>1. CASE q \in evG
        BY <2>1, <1>4, <1>5
    <2>2. CASE q \notin evG
        BY <2>2, <1>5 DEF EvInv, EvRiderWaiting
    <2> QED
        BY <2>1, <2>2
<1>14. EvWaiterAway'
    <2> SUFFICES ASSUME NEW q \in Person, PersonState'[q].waiting
                 PROVE  PersonState'[q].location /= PersonState'[q].destination
        BY DEF EvWaiterAway
    <2>1. CASE q \in evG
        BY <2>1, <1>5, EvDisj DEF EvInv, EvTypeOK
    <2>2. CASE q \notin evG
        BY <2>2, <1>5 DEF EvInv, EvWaiterAway
    <2> QED
        BY <2>1, <2>2
<1>15. EvRiderButton'
    <2> SUFFICES ASSUME NEW q \in Person, NEW e2 \in Elevator, PersonState'[q].location = e2
                 PROVE  \/ PersonState'[q].destination \in ElevatorState'[e2].buttonsPressed
                        \/ ElevatorState'[e2].doorsOpen /\ PersonState'[q].destination = ElevatorState'[e2].floor
        BY DEF EvRiderButton
    <2>1. CASE q \in evG
        <3>1. e2 = e
            BY <2>1, <1>5
        <3>2. PersonState'[q].destination \in evDests
            BY <2>1, <1>5
        <3> QED
            BY <3>1, <3>2, <1>6
    <2>2. CASE q \notin evG
        <3>1. PersonState'[q] = PersonState[q]
            BY <2>2, <1>5
        <3>2. CASE e2 = e
            BY <3>1, <3>2, <1>6 DEF EvInv, EvRiderButton
        <3>3. CASE e2 /= e
            BY <3>1, <3>3, <1>6 DEF EvInv, EvRiderButton
        <3> QED
            BY <3>2, <3>3
    <2> QED
        BY <2>1, <2>2
<1>16. EvOpenNoButton'
    <2>1. evF \notin ElevatorState[e].buttonsPressed
        BY <1>1 DEF EvInv, EvOpenNoButton
    <2>2. evF \notin evDests
        BY <1>4
    <2> QED
        BY <2>1, <2>2, <1>6 DEF EvInv, EvOpenNoButton
<1>17. EvOpenNoCall'
    BY <1>3, <1>6 DEF EvInv, EvOpenNoCall
<1>18. EvStatClosed'
    BY <1>6 DEF EvInv, EvStatClosed
<1>19. EvStatEmpty'
    <2> SUFFICES ASSUME NEW e2 \in Elevator, NEW q \in Person,
                        ElevatorState'[e2].direction = "Stationary"
                 PROVE  PersonState'[q].location /= e2
        BY DEF EvStatEmpty
    <2>1. CASE q \in evG
        <3>1. PersonState'[q].location = e
            BY <2>1, <1>5
        <3>2. ElevatorState'[e].direction /= "Stationary"
            BY <1>1, <1>6 DEF Direction
        <3> QED
            BY <3>1, <3>2
    <2>2. CASE q \notin evG
        <3>1. PersonState'[q] = PersonState[q]
            BY <2>2, <1>5
        <3>2. ElevatorState[e2].direction = "Stationary"
            BY <1>6
        <3> QED
            BY <3>1, <3>2 DEF EvInv, EvStatEmpty
    <2> QED
        BY <2>1, <2>2
<1> QED
    BY <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, <1>19 DEF EvInv

LEMMA EvExitLemma ==
    ASSUME EvInv, NEW e \in Elevator, ExitElevator(e)
    PROVE  EvInv'
<1> DEFINE evF == ElevatorState[e].floor
           evX == {q \in Person : PersonState[q].location = e /\ PersonState[q].destination = evF}
<1>1. /\ ElevatorState[e].doorsOpen
      /\ PersonState' = [q \in Person |-> IF q \in evX
                                          THEN [PersonState[q] EXCEPT !.location = evF, !.waiting = FALSE]
                                          ELSE PersonState[q]]
      /\ ActiveElevatorCalls' = ActiveElevatorCalls
      /\ ElevatorState' = ElevatorState
    BY DEF ExitElevator
<1>2. evF \in Floor /\ evF \notin ElevatorState[e].buttonsPressed
    BY <1>1 DEF EvInv, EvTypeOK, EvOpenNoButton
<1>3. /\ \A q \in Person : q \notin evX => PersonState'[q] = PersonState[q]
      /\ \A q \in evX : /\ PersonState'[q].location = evF
                        /\ PersonState'[q].waiting = FALSE
                        /\ PersonState'[q].destination = PersonState[q].destination
      /\ PersonState' \in [Person -> [location : Floor \cup Elevator, destination : Floor, waiting : BOOLEAN]]
    BY <1>1, <1>2 DEF EvInv, EvTypeOK
<1>4. \A q \in evX : \A e2 \in Elevator : PersonState'[q].location /= e2
    BY <1>2, <1>3, EvDisj
<1>5. EvTypeOK'
    BY <1>1, <1>3 DEF EvInv, EvTypeOK
<1>6. EvButtonOwner'
    <2> SUFFICES ASSUME NEW e2 \in Elevator, NEW b \in ElevatorState'[e2].buttonsPressed
                 PROVE  \E q \in Person : PersonState'[q].location = e2 /\ PersonState'[q].destination = b
        BY DEF EvButtonOwner
    <2>1. PICK q \in Person : PersonState[q].location = e2 /\ PersonState[q].destination = b
        BY <1>1 DEF EvInv, EvButtonOwner
    <2>2. q \notin evX
        BY <2>1, <1>1, <1>2
    <2> QED
        BY <2>1, <2>2, <1>3
<1>7. EvRiderDir'
    BY <1>1, <1>3, <1>4 DEF EvInv, EvRiderDir
<1>8. EvCallWaiter'
    <2> SUFFICES ASSUME NEW c \in ActiveElevatorCalls'
                 PROVE  \E q \in Person : /\ PersonState'[q].location = c.floor
                                          /\ PersonState'[q].waiting
                                          /\ EvDir(PersonState'[q].location, PersonState'[q].destination) = c.direction
        BY DEF EvCallWaiter
    <2>1. c \in ActiveElevatorCalls /\ c.floor \in Floor
        BY <1>1 DEF EvInv, EvTypeOK, ElevatorCall
    <2>2. PICK w \in Person : /\ PersonState[w].location = c.floor
                              /\ PersonState[w].waiting
                              /\ EvDir(PersonState[w].location, PersonState[w].destination) = c.direction
        BY <2>1 DEF EvInv, EvCallWaiter
    <2>3. w \notin evX
        BY <2>1, <2>2, EvDisj
    <2> QED
        BY <2>2, <2>3, <1>3
<1>9. EvRiderWaiting'
    BY <1>3, <1>4 DEF EvInv, EvRiderWaiting
<1>10. EvWaiterAway'
    BY <1>3 DEF EvInv, EvWaiterAway
<1>11. EvRiderButton'
    BY <1>1, <1>3, <1>4 DEF EvInv, EvRiderButton
<1>12. EvOpenNoButton'
    BY <1>1 DEF EvInv, EvOpenNoButton
<1>13. EvOpenNoCall'
    BY <1>1 DEF EvInv, EvOpenNoCall
<1>14. EvStatClosed'
    BY <1>1 DEF EvInv, EvStatClosed
<1>15. EvStatEmpty'
    BY <1>1, <1>3, <1>4 DEF EvInv, EvStatEmpty
<1> QED
    BY <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15 DEF EvInv

LEMMA EvCloseLemma ==
    ASSUME EvInv, NEW e \in Elevator, CloseElevatorDoors(e)
    PROVE  EvInv'
<1>1. /\ ~ENABLED ExitElevator(e)
      /\ ElevatorState[e].doorsOpen
      /\ ElevatorState' = [ElevatorState EXCEPT ![e] = [@ EXCEPT !.doorsOpen = FALSE]]
      /\ PersonState' = PersonState
      /\ ActiveElevatorCalls' = ActiveElevatorCalls
    BY DEF CloseElevatorDoors
<1>2. \A q \in Person : ~(PersonState[q].location = e /\ PersonState[q].destination = ElevatorState[e].floor)
    BY <1>1, EvExitEnabled
<1>3. /\ ElevatorState'[e].floor = ElevatorState[e].floor
      /\ ElevatorState'[e].direction = ElevatorState[e].direction
      /\ ElevatorState'[e].doorsOpen = FALSE
      /\ ElevatorState'[e].buttonsPressed = ElevatorState[e].buttonsPressed
      /\ \A e2 \in Elevator : e2 /= e => ElevatorState'[e2] = ElevatorState[e2]
      /\ ElevatorState' \in [Elevator -> [floor : Floor, direction : Direction \cup {"Stationary"},
                                          doorsOpen : BOOLEAN, buttonsPressed : SUBSET Floor]]
    BY <1>1 DEF EvInv, EvTypeOK
<1>4. EvTypeOK'
    BY <1>1, <1>3 DEF EvInv, EvTypeOK
<1>5. EvButtonOwner'
    BY <1>1, <1>3 DEF EvInv, EvButtonOwner
<1>6. EvRiderDir'
    BY <1>1, <1>3 DEF EvInv, EvRiderDir
<1>7. EvCallWaiter'
    BY <1>1 DEF EvInv, EvCallWaiter
<1>8. EvRiderWaiting'
    BY <1>1 DEF EvInv, EvRiderWaiting
<1>9. EvWaiterAway'
    BY <1>1 DEF EvInv, EvWaiterAway
<1>10. EvRiderButton'
    BY <1>1, <1>2, <1>3 DEF EvInv, EvRiderButton
<1>11. EvOpenNoButton'
    BY <1>1, <1>3 DEF EvInv, EvOpenNoButton
<1>12. EvOpenNoCall'
    BY <1>1, <1>3 DEF EvInv, EvOpenNoCall
<1>13. EvStatClosed'
    BY <1>1, <1>3 DEF EvInv, EvStatClosed
<1>14. EvStatEmpty'
    BY <1>1, <1>3 DEF EvInv, EvStatEmpty
<1> QED
    BY <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14 DEF EvInv

LEMMA EvMoveLemma ==
    ASSUME EvInv, NEW e \in Elevator, MoveElevator(e)
    PROVE  EvInv'
<1> DEFINE evF == ElevatorState[e].floor
           evN == IF ElevatorState[e].direction = "Up" THEN evF + 1 ELSE evF - 1
<1>1. /\ ElevatorState[e].direction /= "Stationary"
      /\ ~ElevatorState[e].doorsOpen
      /\ evF \notin ElevatorState[e].buttonsPressed
      /\ evN \in Floor
      /\ ElevatorState' = [ElevatorState EXCEPT ![e] = [@ EXCEPT !.floor = evN]]
      /\ PersonState' = PersonState
      /\ ActiveElevatorCalls' = ActiveElevatorCalls
    BY DEF MoveElevator
<1>2. /\ ElevatorState'[e].floor = evN
      /\ ElevatorState'[e].direction = ElevatorState[e].direction
      /\ ElevatorState'[e].doorsOpen = ElevatorState[e].doorsOpen
      /\ ElevatorState'[e].buttonsPressed = ElevatorState[e].buttonsPressed
      /\ \A e2 \in Elevator : e2 /= e => ElevatorState'[e2] = ElevatorState[e2]
      /\ ElevatorState' \in [Elevator -> [floor : Floor, direction : Direction \cup {"Stationary"},
                                          doorsOpen : BOOLEAN, buttonsPressed : SUBSET Floor]]
    BY <1>1 DEF EvInv, EvTypeOK
<1>3. EvTypeOK'
    BY <1>1, <1>2 DEF EvInv, EvTypeOK
<1>4. EvButtonOwner'
    BY <1>1, <1>2 DEF EvInv, EvButtonOwner
<1>5. EvRiderDir'
    <2> SUFFICES ASSUME NEW q \in Person, NEW e2 \in Elevator,
                        PersonState[q].location = e2,
                        ElevatorState'[e2].floor /= PersonState[q].destination
                 PROVE  ElevatorState'[e2].direction = EvDir(ElevatorState'[e2].floor, PersonState[q].destination)
        BY <1>1 DEF EvRiderDir
    <2>1. CASE e2 = e
        <3> DEFINE evT == PersonState[q].destination
        <3>1. evT \in ElevatorState[e].buttonsPressed
            BY <2>1, <1>1 DEF EvInv, EvRiderButton
        <3>2. evT /= evF
            BY <3>1, <1>1
        <3>3. ElevatorState[e].direction = EvDir(evF, evT)
            BY <3>2, <2>1 DEF EvInv, EvRiderDir
        <3>4. evF \in Int /\ evT \in Int /\ evN \in Int
            BY <1>1 DEF EvInv, EvTypeOK, Floor
        <3>5. evN /= evT
            BY <2>1, <1>2
        <3> QED
            BY <3>2, <3>3, <3>4, <3>5, <2>1, <1>2 DEF EvDir
    <2>2. CASE e2 /= e
        BY <2>2, <1>1, <1>2 DEF EvInv, EvRiderDir
    <2> QED
        BY <2>1, <2>2
<1>6. EvCallWaiter'
    BY <1>1 DEF EvInv, EvCallWaiter
<1>7. EvRiderWaiting'
    BY <1>1 DEF EvInv, EvRiderWaiting
<1>8. EvWaiterAway'
    BY <1>1 DEF EvInv, EvWaiterAway
<1>9. EvRiderButton'
    BY <1>1, <1>2 DEF EvInv, EvRiderButton
<1>10. EvOpenNoButton'
    BY <1>1, <1>2 DEF EvInv, EvOpenNoButton
<1>11. EvOpenNoCall'
    BY <1>1, <1>2 DEF EvInv, EvOpenNoCall
<1>12. EvStatClosed'
    BY <1>1, <1>2 DEF EvInv, EvStatClosed
<1>13. EvStatEmpty'
    BY <1>1, <1>2 DEF EvInv, EvStatEmpty
<1> QED
    BY <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13 DEF EvInv

LEMMA EvStopLemma ==
    ASSUME EvInv, NEW e \in Elevator, StopElevator(e)
    PROVE  EvInv'
<1> DEFINE evF == ElevatorState[e].floor
           evN == IF ElevatorState[e].direction = "Up" THEN evF + 1 ELSE evF - 1
<1>1. /\ ~ENABLED OpenElevatorDoors(e)
      /\ ~ElevatorState[e].doorsOpen
      /\ evN \notin Floor
      /\ ElevatorState' = [ElevatorState EXCEPT ![e] = [@ EXCEPT !.direction = "Stationary"]]
      /\ PersonState' = PersonState
      /\ ActiveElevatorCalls' = ActiveElevatorCalls
    BY DEF StopElevator
<1>2. evF \notin ElevatorState[e].buttonsPressed
    BY <1>1, EvOpenEnabled
<1>3. \A q \in Person : PersonState[q].location /= e
    <2> SUFFICES ASSUME NEW q \in Person, PersonState[q].location = e PROVE FALSE
        OBVIOUS
    <2> DEFINE evT == PersonState[q].destination
    <2>1. evT \in ElevatorState[e].buttonsPressed
        BY <1>1 DEF EvInv, EvRiderButton
    <2>2. evT /= evF
        BY <2>1, <1>2
    <2>3. ElevatorState[e].direction = EvDir(evF, evT)
        BY <2>2 DEF EvInv, EvRiderDir
    <2>4. evF \in Floor /\ evT \in Floor
        BY DEF EvInv, EvTypeOK
    <2> QED
        BY <2>2, <2>3, <2>4, <1>1, FloorCountIsInteger DEF EvDir, Floor
<1>4. /\ ElevatorState'[e].floor = ElevatorState[e].floor
      /\ ElevatorState'[e].direction = "Stationary"
      /\ ElevatorState'[e].doorsOpen = ElevatorState[e].doorsOpen
      /\ ElevatorState'[e].buttonsPressed = ElevatorState[e].buttonsPressed
      /\ \A e2 \in Elevator : e2 /= e => ElevatorState'[e2] = ElevatorState[e2]
      /\ ElevatorState' \in [Elevator -> [floor : Floor, direction : Direction \cup {"Stationary"},
                                          doorsOpen : BOOLEAN, buttonsPressed : SUBSET Floor]]
    BY <1>1 DEF EvInv, EvTypeOK
<1>5. EvTypeOK'
    BY <1>1, <1>4 DEF EvInv, EvTypeOK
<1>6. EvButtonOwner'
    BY <1>1, <1>4 DEF EvInv, EvButtonOwner
<1>7. EvRiderDir'
    BY <1>1, <1>3, <1>4 DEF EvInv, EvRiderDir
<1>8. EvCallWaiter'
    BY <1>1 DEF EvInv, EvCallWaiter
<1>9. EvRiderWaiting'
    BY <1>1 DEF EvInv, EvRiderWaiting
<1>10. EvWaiterAway'
    BY <1>1 DEF EvInv, EvWaiterAway
<1>11. EvRiderButton'
    BY <1>1, <1>4 DEF EvInv, EvRiderButton
<1>12. EvOpenNoButton'
    BY <1>1, <1>4 DEF EvInv, EvOpenNoButton
<1>13. EvOpenNoCall'
    BY <1>1, <1>4 DEF EvInv, EvOpenNoCall
<1>14. EvStatClosed'
    BY <1>1, <1>4 DEF EvInv, EvStatClosed
<1>15. EvStatEmpty'
    BY <1>1, <1>3, <1>4 DEF EvInv, EvStatEmpty
<1> QED
    BY <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15 DEF EvInv

LEMMA EvDispatchShape ==
    ASSUME NEW c, DispatchElevator(c)
    PROVE  /\ PersonState' = PersonState
           /\ ActiveElevatorCalls' = ActiveElevatorCalls
           /\ \/ ElevatorState' = ElevatorState
              \/ \E k \in Elevator :
                    /\ ElevatorState[k].direction = "Stationary"
                    /\ ElevatorState' = [ElevatorState EXCEPT ![k] = [@ EXCEPT !.floor = c.floor,
                                                                               !.direction = c.direction]]
BY Zenon DEF DispatchElevator

LEMMA EvDispatchLemma ==
    ASSUME EvInv, NEW c \in ElevatorCall, DispatchElevator(c)
    PROVE  EvInv'
<1>1. PersonState' = PersonState /\ ActiveElevatorCalls' = ActiveElevatorCalls
    BY EvDispatchShape
<1>2. CASE ElevatorState' = ElevatorState
    BY <1>1, <1>2
    DEF EvInv, EvTypeOK, EvButtonOwner, EvRiderDir, EvCallWaiter, EvRiderWaiting, EvWaiterAway,
        EvRiderButton, EvOpenNoButton, EvOpenNoCall, EvStatClosed, EvStatEmpty
<1>3. CASE \E k \in Elevator :
              /\ ElevatorState[k].direction = "Stationary"
              /\ ElevatorState' = [ElevatorState EXCEPT ![k] = [@ EXCEPT !.floor = c.floor,
                                                                         !.direction = c.direction]]
    <2>1. PICK k \in Elevator :
              /\ ElevatorState[k].direction = "Stationary"
              /\ ElevatorState' = [ElevatorState EXCEPT ![k] = [@ EXCEPT !.floor = c.floor,
                                                                         !.direction = c.direction]]
        BY <1>3
    <2>2. ~ElevatorState[k].doorsOpen
        BY <2>1 DEF EvInv, EvStatClosed
    <2>3. \A q \in Person : PersonState[q].location /= k
        BY <2>1 DEF EvInv, EvStatEmpty
    <2>4. ElevatorState[k].buttonsPressed = {}
        BY <2>3 DEF EvInv, EvButtonOwner
    <2>5. c.floor \in Floor /\ c.direction \in Direction
        BY DEF ElevatorCall
    <2>6. /\ ElevatorState'[k].floor = c.floor
          /\ ElevatorState'[k].direction = c.direction
          /\ ElevatorState'[k].doorsOpen = FALSE
          /\ ElevatorState'[k].buttonsPressed = {}
          /\ \A e2 \in Elevator : e2 /= k => ElevatorState'[e2] = ElevatorState[e2]
          /\ ElevatorState' \in [Elevator -> [floor : Floor, direction : Direction \cup {"Stationary"},
                                              doorsOpen : BOOLEAN, buttonsPressed : SUBSET Floor]]
        BY <2>1, <2>2, <2>4, <2>5 DEF EvInv, EvTypeOK
    <2>7. ElevatorState'[k].direction /= "Stationary"
        BY <2>5, <2>6 DEF Direction
    <2>8. EvTypeOK'
        BY <1>1, <2>6 DEF EvInv, EvTypeOK
    <2>9. EvButtonOwner'
        BY <1>1, <2>6 DEF EvInv, EvButtonOwner
    <2>10. EvRiderDir'
        BY <1>1, <2>3, <2>6 DEF EvInv, EvRiderDir
    <2>11. EvCallWaiter'
        BY <1>1 DEF EvInv, EvCallWaiter
    <2>12. EvRiderWaiting'
        BY <1>1 DEF EvInv, EvRiderWaiting
    <2>13. EvWaiterAway'
        BY <1>1 DEF EvInv, EvWaiterAway
    <2>14. EvRiderButton'
        BY <1>1, <2>3, <2>6 DEF EvInv, EvRiderButton
    <2>15. EvOpenNoButton'
        BY <1>1, <2>6 DEF EvInv, EvOpenNoButton
    <2>16. EvOpenNoCall'
        BY <1>1, <2>6 DEF EvInv, EvOpenNoCall
    <2>17. EvStatClosed'
        BY <1>1, <2>6 DEF EvInv, EvStatClosed
    <2>18. EvStatEmpty'
        BY <1>1, <2>3, <2>6, <2>7 DEF EvInv, EvStatEmpty
    <2> QED
        BY <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14, <2>15, <2>16, <2>17, <2>18 DEF EvInv
<1> QED
    BY <1>2, <1>3, EvDispatchShape

LEMMA EvNextLemma == EvInv /\ [Next]_Vars => EvInv'
<1> SUFFICES ASSUME EvInv, [Next]_Vars PROVE EvInv'
    OBVIOUS
<1>1. CASE \E p \in Person : PickNewDestination(p)
    BY <1>1, EvPickLemma
<1>2. CASE \E p \in Person : CallElevator(p)
    BY <1>2, EvCallLemma
<1>3. CASE \E e \in Elevator : OpenElevatorDoors(e)
    BY <1>3, EvOpenLemma
<1>4. CASE \E e \in Elevator : EnterElevator(e)
    BY <1>4, EvEnterLemma
<1>5. CASE \E e \in Elevator : ExitElevator(e)
    BY <1>5, EvExitLemma
<1>6. CASE \E e \in Elevator : CloseElevatorDoors(e)
    BY <1>6, EvCloseLemma
<1>7. CASE \E e \in Elevator : MoveElevator(e)
    BY <1>7, EvMoveLemma
<1>8. CASE \E e \in Elevator : StopElevator(e)
    BY <1>8, EvStopLemma
<1>9. CASE \E c \in ElevatorCall : DispatchElevator(c)
    BY <1>9, EvDispatchLemma
<1>10. CASE UNCHANGED Vars
    BY <1>10, EvStutterLemma
<1> QED
    BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10 DEF Next

LEMMA EvInvSafe == EvInv => SafetyInvariant
<1> SUFFICES ASSUME EvInv PROVE SafetyInvariant
    OBVIOUS
<1>1. \A e \in Elevator : \A f \in ElevatorState[e].buttonsPressed :
          \E p \in Person : PersonState[p].location = e /\ PersonState[p].destination = f
    BY DEF EvInv, EvButtonOwner
<1>2. \A p \in Person : \A e \in Elevator :
          (PersonState[p].location = e /\ ElevatorState[e].floor /= PersonState[p].destination) =>
              ElevatorState[e].direction = GetDirection[<<ElevatorState[e].floor, PersonState[p].destination>>]
    BY EvGetDir DEF EvInv, EvRiderDir, EvTypeOK
<1>3. \A c \in ActiveElevatorCalls : PeopleWaiting[<<c.floor, c.direction>>] /= {}
    <2> SUFFICES ASSUME NEW c \in ActiveElevatorCalls
                 PROVE  PeopleWaiting[<<c.floor, c.direction>>] /= {}
        OBVIOUS
    <2>1. c.floor \in Floor /\ c.direction \in Direction
        BY DEF EvInv, EvTypeOK, ElevatorCall
    <2>2. PICK w \in Person : /\ PersonState[w].location = c.floor
                              /\ PersonState[w].waiting
                              /\ EvDir(PersonState[w].location, PersonState[w].destination) = c.direction
        BY DEF EvInv, EvCallWaiter
    <2>3. GetDirection[<<PersonState[w].location, PersonState[w].destination>>] = c.direction
        BY <2>1, <2>2, EvGetDir DEF EvInv, EvTypeOK
    <2>4. w \in PeopleWaiting[<<c.floor, c.direction>>]
        BY <2>1, <2>2, <2>3, EvPW
    <2> QED
        BY <2>4
<1> QED
    BY <1>1, <1>2, <1>3 DEF SafetyInvariant
\* END AGENT HELPERS

THEOREM SafetyCorrect == Spec => []SafetyInvariant
\* BEGIN AGENT PROOF tlaplus_examples_MultiCarElevator/Elevator_proof_SafetyCorrect.tla
<1>1. Init => EvInv
    BY EvInitLemma
<1>2. EvInv /\ [Next]_Vars => EvInv'
    BY EvNextLemma
<1>3. EvInv => SafetyInvariant
    BY EvInvSafe
<1> QED
    BY <1>1, <1>2, <1>3, PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_MultiCarElevator/Elevator_proof_SafetyCorrect.tla
====
