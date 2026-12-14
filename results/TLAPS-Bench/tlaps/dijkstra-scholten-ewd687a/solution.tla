---- MODULE EWD687a_proof ----
EXTENDS EWD687a_proofDefs

\* BEGIN AGENT HELPERS
\* Inductive invariant InvX:
\*  - TypeOKX:   type correctness;
\*  - CountersX: each unacknowledged message on edge e is in transit, received
\*               but unacknowledged, or has its ack in transit;
\*  - UpInvX:    a non-neutral non-leader has an upEdge, and every upEdge
\*               carries an unacknowledged message (so the parent is non-neutral);
\*  - DepthInvX: upEdges are acyclic: some depth function decreases from a
\*               process to its parent.
\* If the leader is neutral, the non-neutral non-leaders are closed under
\* taking parents, so induction on depth shows there are none (DT1Inv).
TypeOKX == /\ active \in [Procs -> BOOLEAN]
           /\ sentUnacked \in [Edges -> Nat]
           /\ rcvdUnacked \in [Edges -> Nat]
           /\ msgs \in [Edges -> Nat]
           /\ acks \in [Edges -> Nat]
           /\ upEdge \in [Procs \ {Leader} -> Edges \cup {NotAnEdge}]

CountersX == \A e \in Edges : sentUnacked[e] = rcvdUnacked[e] + acks[e] + msgs[e]

UpInvX == \A q \in Procs \ {Leader} :
            /\ upEdge[q] # NotAnEdge => /\ upEdge[q] \in InEdges(q)
                                        /\ rcvdUnacked[upEdge[q]] > 0
            /\ ~neutral(q) => upEdge[q] # NotAnEdge

DepthOKX(dep, ue) == \A q \in Procs \ {Leader} : ue[q] # NotAnEdge => dep[ue[q][1]] < dep[q]

DepthInvX == \E dep \in [Procs -> Nat] : DepthOKX(dep, upEdge)

InvX == TypeOKX /\ CountersX /\ UpInvX /\ DepthInvX

LEMMA EdgeBasicsX ==
  /\ Leader \in Procs
  /\ \A e \in Edges : /\ e \in Procs \X Procs
                      /\ e[1] \in Procs
                      /\ e[2] \in Procs
                      /\ e[1] # e[2]
                      /\ e[2] # Leader
                      /\ e # NotAnEdge
<1>1. Leader \in Procs BY EdgeFacts, SMTT("r10")
<1>2. ASSUME NEW e \in Edges PROVE e[2] # Leader
  <2>1. e \notin InEdges(Leader) BY EdgeFacts, SMTT("r10")
  <2>. QED BY <2>1, SMTT("r10") DEF InEdges
<1>3. ASSUME NEW e \in Edges PROVE e # NotAnEdge
  BY EdgeFacts, SMTT("r10") DEF NotAnEdge
<1>4. ASSUME NEW e \in Edges PROVE e \in Procs \X Procs /\ e[1] # e[2]
  BY EdgeFacts, SMTT("r10")
<1>5. ASSUME NEW e \in Edges PROVE e[1] \in Procs /\ e[2] \in Procs
  BY <1>4, SMTT("r10")
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, SMTT("r10")

LEMMA ParentActiveX ==
  ASSUME TypeOKX, CountersX, UpInvX, NEW q \in Procs \ {Leader}, upEdge[q] # NotAnEdge
  PROVE  /\ upEdge[q] \in Edges
         /\ upEdge[q][2] = q
         /\ upEdge[q][1] \in Procs
         /\ upEdge[q][1] # q
         /\ ~neutral(upEdge[q][1])
<1>1. upEdge[q] \in InEdges(q) /\ rcvdUnacked[upEdge[q]] > 0 BY SMTT("r10") DEF UpInvX
<1>2. upEdge[q] \in Edges /\ upEdge[q][2] = q BY <1>1, SMTT("r10") DEF InEdges
<1>3. upEdge[q][1] \in Procs /\ upEdge[q][1] # q BY <1>2, EdgeBasicsX, SMTT("r10")
<1>4. sentUnacked[upEdge[q]] > 0
  <2>1. sentUnacked[upEdge[q]] = rcvdUnacked[upEdge[q]] + acks[upEdge[q]] + msgs[upEdge[q]]
        BY <1>2, SMTT("r10") DEF CountersX
  <2>2. rcvdUnacked[upEdge[q]] \in Nat /\ acks[upEdge[q]] \in Nat /\ msgs[upEdge[q]] \in Nat
        BY <1>2, SMTT("r10") DEF TypeOKX
  <2>. QED BY <1>1, <2>1, <2>2, SMTT("r10")
<1>5. upEdge[q] \in OutEdges(upEdge[q][1]) BY <1>2, SMTT("r10") DEF OutEdges
<1>. QED BY <1>2, <1>3, <1>4, <1>5, SMTT("r10") DEF neutral

LEMMA InitInvX == Init => InvX
<1> SUFFICES ASSUME Init PROVE InvX BY SMTT("r10")
<1>1. TypeOKX BY EdgeBasicsX, SMTT("r10") DEF Init, TypeOKX
<1>2. CountersX BY SMTT("r10") DEF Init, CountersX
<1>3. UpInvX BY EdgeBasicsX, SMTT("r10") DEF Init, UpInvX, neutral, InEdges, OutEdges
<1>4. DepthInvX
  <2>1. DepthOKX([q \in Procs |-> 0], upEdge) BY SMTT("r10") DEF Init, DepthOKX
  <2>2. [q \in Procs |-> 0] \in [Procs -> Nat] BY SMTT("r10")
  <2>. QED BY <2>1, <2>2, SMTT("r10") DEF DepthInvX
<1>. QED BY <1>1, <1>2, <1>3, <1>4, SMTT("r10") DEF InvX

LEMMA InvDT1X == InvX => DT1Inv
<1> SUFFICES ASSUME InvX, neutral(Leader), NEW p0 \in Procs \ {Leader}, ~neutral(p0)
             PROVE FALSE
    BY SMTT("r10") DEF DT1Inv
<1>1. PICK dep \in [Procs -> Nat] : DepthOKX(dep, upEdge) BY SMTT("r10") DEF InvX, DepthInvX
<1> DEFINE NNX == {q \in Procs \ {Leader} : ~neutral(q)}
<1>2. \A q \in NNX : \E r \in NNX : dep[r] < dep[q]
  <2> SUFFICES ASSUME NEW q \in NNX PROVE \E r \in NNX : dep[r] < dep[q]
      BY SMTT("r10")
  <2>1. upEdge[q] # NotAnEdge BY SMTT("r10") DEF InvX, UpInvX
  <2>2. upEdge[q][1] \in Procs /\ ~neutral(upEdge[q][1]) BY <2>1, ParentActiveX, SMTT("r10") DEF InvX
  <2>3. upEdge[q][1] # Leader BY <2>2, SMTT("r10")
  <2>4. upEdge[q][1] \in NNX BY <2>2, <2>3, SMTT("r10")
  <2>5. dep[upEdge[q][1]] < dep[q] BY <2>1, <1>1, SMTT("r10") DEF DepthOKX
  <2>. QED BY <2>4, <2>5, SMTT("r10")
<1> DEFINE QX(n) == \A q \in NNX : dep[q] > n
<1>3. QX(0)
  <2> SUFFICES ASSUME NEW q1 \in NNX PROVE dep[q1] > 0 BY SMTT("r10")
  <2>1. PICK r \in NNX : dep[r] < dep[q1] BY <1>2, SMTT("r10")
  <2>2. dep[r] \in Nat /\ dep[q1] \in Nat BY <1>1, SMTT("r10")
  <2>. QED BY <2>1, <2>2, SMTT("r10")
<1>4. \A n \in Nat : QX(n) => QX(n+1)
  <2> SUFFICES ASSUME NEW n \in Nat, QX(n), NEW q1 \in NNX PROVE dep[q1] > n+1 BY SMTT("r10")
  <2>1. PICK r \in NNX : dep[r] < dep[q1] BY <1>2, SMTT("r10")
  <2>2. dep[r] > n BY <2>1, SMTT("r10")
  <2>3. dep[r] \in Nat /\ dep[q1] \in Nat BY <1>1, SMTT("r10")
  <2>. QED BY <2>1, <2>2, <2>3, SMTT("r10")
<1>5. \A n \in Nat : QX(n)
  <2> HIDE DEF QX
  <2>. QED BY <1>3, <1>4, NatInduction, Isa
<1>6. p0 \in NNX BY SMTT("r10")
<1>7. dep[p0] \in Nat BY <1>1, SMTT("r10")
<1>. QED BY <1>5, <1>6, <1>7, SMTT("r10")

LEMMA StutterStepX ==
  ASSUME InvX, UNCHANGED vars
  PROVE  InvX'
<1>1. /\ active' = active /\ msgs' = msgs /\ acks' = acks
      /\ sentUnacked' = sentUnacked /\ rcvdUnacked' = rcvdUnacked /\ upEdge' = upEdge
      BY SMTT("r10") DEF vars
<1>a. TypeOKX BY SMTT("r10") DEF InvX
<1>b. CountersX BY SMTT("r10") DEF InvX
<1>c. UpInvX BY SMTT("r10") DEF InvX
<1>d. PICK dep \in [Procs -> Nat] : DepthOKX(dep, upEdge) BY SMTT("r10") DEF InvX, DepthInvX
<1>2. TypeOKX' BY <1>1, <1>a, SMTT("r10") DEF TypeOKX
<1>3. CountersX' BY <1>1, <1>b, SMTT("r10") DEF CountersX
<1>4. UpInvX' BY <1>1, <1>c, SMTT("r10") DEF UpInvX, neutral
<1>5. DepthOKX(dep, upEdge') BY <1>1, <1>d, SMTT("r10")
<1>. QED BY <1>2, <1>3, <1>4, <1>5, SMTT("r10") DEF InvX, DepthInvX

LEMMA SendMsgStepX ==
  ASSUME InvX, NEW p \in Procs, SendMsg(p)
  PROVE  InvX'
<1>. USE EdgeBasicsX
<1>a. TypeOKX BY SMTT("r10") DEF InvX
<1>b. CountersX BY SMTT("r10") DEF InvX
<1>c. UpInvX BY SMTT("r10") DEF InvX
<1>d. PICK dep \in [Procs -> Nat] : DepthOKX(dep, upEdge) BY SMTT("r10") DEF InvX, DepthInvX
<1>1. PICK e \in OutEdges(p) : /\ sentUnacked' = [sentUnacked EXCEPT ![e] = @ + 1]
                                /\ msgs' = [msgs EXCEPT ![e] = @ + 1]
      BY SMTT("r10") DEF SendMsg
<1>2. /\ active[p]
      /\ active' = active /\ acks' = acks /\ rcvdUnacked' = rcvdUnacked /\ upEdge' = upEdge
      BY SMTT("r10") DEF SendMsg
<1>3. e \in Edges /\ e[1] = p BY SMTT("r10") DEF OutEdges
<1>4. \A x \in Edges : sentUnacked'[x] = IF x = e THEN sentUnacked[x] + 1 ELSE sentUnacked[x]
      BY <1>1, <1>3, <1>a, SMTT("r10") DEF TypeOKX
<1>5. \A x \in Edges : msgs'[x] = IF x = e THEN msgs[x] + 1 ELSE msgs[x]
      BY <1>1, <1>3, <1>a, SMTT("r10") DEF TypeOKX
<1>6. TypeOKX'
  <2>1. sentUnacked' \in [Edges -> Nat]
    <3>1. sentUnacked \in [Edges -> Nat] BY <1>a, SMTT("r10") DEF TypeOKX
    <3>2. sentUnacked' = [sentUnacked EXCEPT ![e] = @ + 1] BY <1>1, SMTT("r10")
    <3>. QED BY <3>1, <3>2, <1>3, SMTT("r10")
  <2>2. msgs' \in [Edges -> Nat]
    <3>1. msgs \in [Edges -> Nat] BY <1>a, SMTT("r10") DEF TypeOKX
    <3>2. msgs' = [msgs EXCEPT ![e] = @ + 1] BY <1>1, SMTT("r10")
    <3>. QED BY <3>1, <3>2, <1>3, SMTT("r10")
  <2>. QED BY <2>1, <2>2, <1>2, <1>a, SMTT("r10") DEF TypeOKX
<1>7. CountersX'
  <2> SUFFICES ASSUME NEW x \in Edges
               PROVE sentUnacked'[x] = rcvdUnacked'[x] + acks'[x] + msgs'[x]
      BY SMTT("r10") DEF CountersX
  <2>1. sentUnacked[x] = rcvdUnacked[x] + acks[x] + msgs[x] BY <1>b, SMTT("r10") DEF CountersX
  <2>2. /\ rcvdUnacked[x] \in Nat /\ acks[x] \in Nat
        /\ msgs[x] \in Nat /\ sentUnacked[x] \in Nat
        BY <1>a, SMTT("r10") DEF TypeOKX
  <2>3. CASE x = e
    <3>1. sentUnacked'[x] = sentUnacked[x] + 1 /\ msgs'[x] = msgs[x] + 1 BY <2>3, <1>4, <1>5, SMTT("r10")
    <3>. QED BY <3>1, <2>1, <2>2, <1>2, SMTT("r10")
  <2>4. CASE x # e
    <3>1. sentUnacked'[x] = sentUnacked[x] /\ msgs'[x] = msgs[x] BY <2>4, <1>4, <1>5, SMTT("r10")
    <3>. QED BY <3>1, <2>1, <1>2, SMTT("r10")
  <2>. QED BY <2>3, <2>4, SMTT("r10")
<1>8. UpInvX'
  <2> SUFFICES ASSUME NEW q \in Procs \ {Leader}
               PROVE /\ upEdge'[q] # NotAnEdge => /\ upEdge'[q] \in InEdges(q)
                                                  /\ rcvdUnacked'[upEdge'[q]] > 0
                     /\ ~neutral(q)' => upEdge'[q] # NotAnEdge
      BY SMTT("r10") DEF UpInvX
  <2>0. /\ upEdge[q] # NotAnEdge => /\ upEdge[q] \in InEdges(q)
                                    /\ rcvdUnacked[upEdge[q]] > 0
        /\ ~neutral(q) => upEdge[q] # NotAnEdge
      BY <1>c, SMTT("r10") DEF UpInvX
  <2>1. upEdge'[q] # NotAnEdge => /\ upEdge'[q] \in InEdges(q)
                                  /\ rcvdUnacked'[upEdge'[q]] > 0
      BY <2>0, <1>2, SMTT("r10")
  <2>2. ~neutral(q)' => upEdge'[q] # NotAnEdge
    <3>1. CASE q = p
      <4>1. ~neutral(p) BY <1>2, SMTT("r10") DEF neutral
      <4>. QED BY <4>1, <3>1, <2>0, <1>2, SMTT("r10")
    <3>2. CASE q # p
      <4>1. \A x \in OutEdges(q) : sentUnacked'[x] = sentUnacked[x]
          BY <1>4, <1>3, <3>2, SMTT("r10") DEF OutEdges
      <4>2. neutral(q)' <=> neutral(q)
          BY <4>1, <1>2, SMTT("r10") DEF neutral
      <4>. QED BY <4>2, <2>0, <1>2, SMTT("r10")
    <3>. QED BY <3>1, <3>2, SMTT("r10")
  <2>. QED BY <2>1, <2>2, SMTT("r10")
<1>9. DepthOKX(dep, upEdge') BY <1>2, <1>d, SMTT("r10")
<1>. QED BY <1>6, <1>7, <1>8, <1>9, SMTT("r10") DEF InvX, DepthInvX

LEMMA SendAckStepX ==
  ASSUME InvX, NEW p \in Procs, SendAck(p)
  PROVE  InvX'
<1>. USE EdgeBasicsX
<1>a. TypeOKX BY SMTT("r10") DEF InvX
<1>b. CountersX BY SMTT("r10") DEF InvX
<1>c. UpInvX BY SMTT("r10") DEF InvX
<1>d. PICK dep \in [Procs -> Nat] : DepthOKX(dep, upEdge) BY SMTT("r10") DEF InvX, DepthInvX
<1>1. PICK e \in InEdges(p) :
                     /\ rcvdUnacked[e] > 0
                     /\ (e = upEdge[p]) =>
                        \/ rcvdUnacked[e] > 1
                        \/ /\ ~ active[p]
                           /\ \A d \in InEdges(p) \ {e} : rcvdUnacked[d] = 0
                           /\ \A d \in OutEdges(p) : sentUnacked[d] = 0
                     /\ rcvdUnacked' = [rcvdUnacked EXCEPT ![e] = @ - 1]
                     /\ acks' = [acks EXCEPT ![e] = @ + 1]
      BY SMTT("r10") DEF SendAck
<1>2. active' = active /\ msgs' = msgs /\ sentUnacked' = sentUnacked
      BY SMTT("r10") DEF SendAck
<1>3. upEdge' = IF neutral(p)' THEN [upEdge EXCEPT ![p] = NotAnEdge] ELSE upEdge
      BY SMTT("r10") DEF SendAck
<1>4. e \in Edges /\ e[2] = p /\ p # Leader BY SMTT("r10") DEF InEdges
<1>5. \A x \in Edges : rcvdUnacked'[x] = IF x = e THEN rcvdUnacked[x] - 1 ELSE rcvdUnacked[x]
      BY <1>1, <1>4, <1>a, SMTT("r10") DEF TypeOKX
<1>6. \A x \in Edges : acks'[x] = IF x = e THEN acks[x] + 1 ELSE acks[x]
      BY <1>1, <1>4, <1>a, SMTT("r10") DEF TypeOKX
<1>7. \A q \in Procs \ {Leader} :
         upEdge'[q] = IF q = p /\ neutral(p)' THEN NotAnEdge ELSE upEdge[q]
      BY <1>3, <1>4, <1>a, SMTT("r10") DEF TypeOKX
<1>8. TypeOKX'
  <2>1. rcvdUnacked' \in [Edges -> Nat]
    <3>1. rcvdUnacked \in [Edges -> Nat] BY <1>a, SMTT("r10") DEF TypeOKX
    <3>2. /\ rcvdUnacked[e] > 0
          /\ rcvdUnacked' = [rcvdUnacked EXCEPT ![e] = @ - 1]
        BY <1>1, SMTT("r10")
    <3>. QED BY <3>1, <3>2, <1>4, SMTT("r10")
  <2>2. acks' \in [Edges -> Nat]
    <3>1. acks \in [Edges -> Nat] BY <1>a, SMTT("r10") DEF TypeOKX
    <3>2. acks' = [acks EXCEPT ![e] = @ + 1] BY <1>1, SMTT("r10")
    <3>. QED BY <3>1, <3>2, <1>4, SMTT("r10")
  <2>3. upEdge' \in [Procs \ {Leader} -> Edges \cup {NotAnEdge}]
        BY <1>3, <1>4, <1>a, SMTT("r10") DEF TypeOKX
  <2>. QED BY <2>1, <2>2, <2>3, <1>2, <1>a, SMTT("r10") DEF TypeOKX
<1>9. CountersX'
  <2> SUFFICES ASSUME NEW x \in Edges
               PROVE sentUnacked'[x] = rcvdUnacked'[x] + acks'[x] + msgs'[x]
      BY SMTT("r10") DEF CountersX
  <2>1. sentUnacked[x] = rcvdUnacked[x] + acks[x] + msgs[x] BY <1>b, SMTT("r10") DEF CountersX
  <2>2. /\ rcvdUnacked[x] \in Nat /\ acks[x] \in Nat
        /\ msgs[x] \in Nat /\ sentUnacked[x] \in Nat
        BY <1>a, SMTT("r10") DEF TypeOKX
  <2>3. CASE x = e
    <3>1. rcvdUnacked'[x] = rcvdUnacked[x] - 1 /\ acks'[x] = acks[x] + 1 BY <2>3, <1>5, <1>6, SMTT("r10")
    <3>. QED BY <3>1, <2>1, <2>2, <1>2, SMTT("r10")
  <2>4. CASE x # e
    <3>1. rcvdUnacked'[x] = rcvdUnacked[x] /\ acks'[x] = acks[x] BY <2>4, <1>5, <1>6, SMTT("r10")
    <3>. QED BY <3>1, <2>1, <1>2, SMTT("r10")
  <2>. QED BY <2>3, <2>4, SMTT("r10")
<1>10. ~neutral(p) BY <1>1, <1>4, SMTT("r10") DEF neutral
<1>11. upEdge[p] # NotAnEdge /\ upEdge[p] \in InEdges(p) /\ rcvdUnacked[upEdge[p]] > 0
      BY <1>10, <1>4, <1>c, SMTT("r10") DEF UpInvX
<1>12. UpInvX'
  <2> SUFFICES ASSUME NEW q \in Procs \ {Leader}
               PROVE /\ upEdge'[q] # NotAnEdge => /\ upEdge'[q] \in InEdges(q)
                                                  /\ rcvdUnacked'[upEdge'[q]] > 0
                     /\ ~neutral(q)' => upEdge'[q] # NotAnEdge
      BY SMTT("r10") DEF UpInvX
  <2>0. /\ upEdge[q] # NotAnEdge => /\ upEdge[q] \in InEdges(q)
                                    /\ rcvdUnacked[upEdge[q]] > 0
        /\ ~neutral(q) => upEdge[q] # NotAnEdge
      BY <1>c, SMTT("r10") DEF UpInvX
  <2>1. CASE q # p
    <3>1. upEdge'[q] = upEdge[q] BY <1>7, <2>1, SMTT("r10")
    <3>2. upEdge[q] # NotAnEdge => upEdge[q] \in Edges /\ upEdge[q] # e
         BY <2>0, <1>4, <2>1, SMTT("r10") DEF InEdges
    <3>3. upEdge[q] # NotAnEdge => rcvdUnacked'[upEdge[q]] = rcvdUnacked[upEdge[q]]
         BY <3>2, <1>5, SMTT("r10")
    <3>4. \A x \in InEdges(q) : rcvdUnacked'[x] = rcvdUnacked[x]
         BY <1>5, <1>4, <2>1, SMTT("r10") DEF InEdges
    <3>5. neutral(q)' <=> neutral(q)
         BY <3>4, <1>2, SMTT("r10") DEF neutral
    <3>. QED BY <3>1, <3>3, <3>5, <2>0, SMTT("r10")
  <2>2. CASE q = p
    <3>1. CASE neutral(p)'
      <4>1. upEdge'[p] = NotAnEdge BY <1>7, <3>1, <1>4, SMTT("r10")
      <4>. QED BY <4>1, <3>1, <2>2, SMTT("r10")
    <3>2. CASE ~neutral(p)'
      <4>1. upEdge'[p] = upEdge[p] BY <1>7, <3>2, <1>4, SMTT("r10")
      <4>2. rcvdUnacked'[upEdge[p]] > 0
        <5>1. CASE upEdge[p] # e
          <6>1. upEdge[p] \in Edges BY <1>11, SMTT("r10") DEF InEdges
          <6>. QED BY <6>1, <5>1, <1>5, <1>11, SMTT("r10")
        <5>2. CASE upEdge[p] = e
          <6>1. CASE rcvdUnacked[e] > 1
            <7>1. rcvdUnacked'[e] = rcvdUnacked[e] - 1 BY <1>5, <1>4, SMTT("r10")
            <7>2. rcvdUnacked[e] \in Nat BY <1>4, <1>a, SMTT("r10") DEF TypeOKX
            <7>. QED BY <7>1, <7>2, <6>1, <5>2, SMTT("r10")
          <6>2. CASE ~(rcvdUnacked[e] > 1)
            <7>1. /\ ~ active[p]
                  /\ \A dd \in InEdges(p) \ {e} : rcvdUnacked[dd] = 0
                  /\ \A dd \in OutEdges(p) : sentUnacked[dd] = 0
                BY <6>2, <5>2, <1>1, SMTT("r10")
            <7>2. rcvdUnacked[e] = 1 BY <6>2, <1>1, <1>4, <1>a, SMTT("r10") DEF TypeOKX
            <7>3. rcvdUnacked'[e] = 0 BY <7>2, <1>5, <1>4, SMTT("r10")
            <7>4. \A dd \in InEdges(p) : rcvdUnacked'[dd] = 0
                BY <7>1, <7>3, <1>5, SMTT("r10") DEF InEdges
            <7>5. neutral(p)' BY <7>1, <7>4, <1>2, SMTT("r10") DEF neutral
            <7>. QED BY <7>5, <3>2, SMTT("r10")
          <6>. QED BY <6>1, <6>2, SMTT("r10")
        <5>. QED BY <5>1, <5>2, SMTT("r10")
      <4>. QED BY <4>1, <4>2, <1>11, <2>2, SMTT("r10")
    <3>. QED BY <3>1, <3>2, SMTT("r10")
  <2>. QED BY <2>1, <2>2, SMTT("r10")
<1>13. DepthOKX(dep, upEdge')
  <2> SUFFICES ASSUME NEW q \in Procs \ {Leader}, upEdge'[q] # NotAnEdge
               PROVE dep[upEdge'[q][1]] < dep[q]
      BY SMTT("r10") DEF DepthOKX
  <2>1. upEdge'[q] = upEdge[q] BY <1>7, SMTT("r10")
  <2>. QED BY <2>1, <1>d, SMTT("r10") DEF DepthOKX
<1>. QED BY <1>8, <1>9, <1>12, <1>13, SMTT("r10") DEF InvX, DepthInvX

LEMMA RcvMsgStepX ==
  ASSUME InvX, NEW p \in Procs, RcvMsg(p)
  PROVE  InvX'
<1>. USE EdgeBasicsX
<1>a. TypeOKX BY SMTT("r10") DEF InvX
<1>b. CountersX BY SMTT("r10") DEF InvX
<1>c. UpInvX BY SMTT("r10") DEF InvX
<1>d. PICK dep \in [Procs -> Nat] : DepthOKX(dep, upEdge) BY SMTT("r10") DEF InvX, DepthInvX
<1>1. PICK e \in InEdges(p) :
                  /\ msgs[e] > 0
                  /\ msgs' = [msgs EXCEPT ![e] = @ - 1]
                  /\ rcvdUnacked' = [rcvdUnacked EXCEPT ![e] = @ + 1]
                  /\ active' = [active EXCEPT ![p] = TRUE]
                  /\ upEdge' = IF neutral(p) THEN [upEdge EXCEPT ![p] = e]
                                             ELSE upEdge
                  /\ UNCHANGED <<acks, sentUnacked>>
      BY SMTT("r10") DEF RcvMsg
<1>2. acks' = acks /\ sentUnacked' = sentUnacked BY <1>1, SMTT("r10")
<1>3. e \in Edges /\ e[2] = p /\ p # Leader /\ e[1] \in Procs /\ e[1] # p BY SMTT("r10") DEF InEdges
<1>4. \A x \in Edges : msgs'[x] = IF x = e THEN msgs[x] - 1 ELSE msgs[x]
      BY <1>1, <1>3, <1>a, SMTT("r10") DEF TypeOKX
<1>5. \A x \in Edges : rcvdUnacked'[x] = IF x = e THEN rcvdUnacked[x] + 1 ELSE rcvdUnacked[x]
      BY <1>1, <1>3, <1>a, SMTT("r10") DEF TypeOKX
<1>6. \A q \in Procs : active'[q] = IF q = p THEN TRUE ELSE active[q]
      BY <1>1, <1>a, SMTT("r10") DEF TypeOKX
<1>7. \A q \in Procs \ {Leader} : upEdge'[q] = IF q = p /\ neutral(p) THEN e ELSE upEdge[q]
      BY <1>1, <1>3, <1>a, SMTT("r10") DEF TypeOKX
<1>8. TypeOKX'
  <2>1. msgs' \in [Edges -> Nat]
    <3>1. msgs \in [Edges -> Nat] BY <1>a, SMTT("r10") DEF TypeOKX
    <3>2. msgs[e] > 0 /\ msgs' = [msgs EXCEPT ![e] = @ - 1] BY <1>1, SMTT("r10")
    <3>. QED BY <3>1, <3>2, <1>3, SMTT("r10")
  <2>2. rcvdUnacked' \in [Edges -> Nat]
    <3>1. rcvdUnacked \in [Edges -> Nat] BY <1>a, SMTT("r10") DEF TypeOKX
    <3>2. rcvdUnacked' = [rcvdUnacked EXCEPT ![e] = @ + 1] BY <1>1, SMTT("r10")
    <3>. QED BY <3>1, <3>2, <1>3, SMTT("r10")
  <2>3. active' \in [Procs -> BOOLEAN] BY <1>1, <1>a, SMTT("r10") DEF TypeOKX
  <2>4. upEdge' \in [Procs \ {Leader} -> Edges \cup {NotAnEdge}] BY <1>1, <1>3, <1>a, SMTT("r10") DEF TypeOKX
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <1>2, <1>a, SMTT("r10") DEF TypeOKX
<1>9. CountersX'
  <2> SUFFICES ASSUME NEW x \in Edges
               PROVE sentUnacked'[x] = rcvdUnacked'[x] + acks'[x] + msgs'[x]
      BY SMTT("r10") DEF CountersX
  <2>1. sentUnacked[x] = rcvdUnacked[x] + acks[x] + msgs[x] BY <1>b, SMTT("r10") DEF CountersX
  <2>2. /\ rcvdUnacked[x] \in Nat /\ acks[x] \in Nat
        /\ msgs[x] \in Nat /\ sentUnacked[x] \in Nat
        BY <1>a, SMTT("r10") DEF TypeOKX
  <2>3. CASE x = e
    <3>1. rcvdUnacked'[x] = rcvdUnacked[x] + 1 /\ msgs'[x] = msgs[x] - 1 BY <2>3, <1>4, <1>5, SMTT("r10")
    <3>. QED BY <3>1, <2>1, <2>2, <1>2, SMTT("r10")
  <2>4. CASE x # e
    <3>1. rcvdUnacked'[x] = rcvdUnacked[x] /\ msgs'[x] = msgs[x] BY <2>4, <1>4, <1>5, SMTT("r10")
    <3>. QED BY <3>1, <2>1, <1>2, SMTT("r10")
  <2>. QED BY <2>3, <2>4, SMTT("r10")
<1>10. UpInvX'
  <2> SUFFICES ASSUME NEW q \in Procs \ {Leader}
               PROVE /\ upEdge'[q] # NotAnEdge => /\ upEdge'[q] \in InEdges(q)
                                                  /\ rcvdUnacked'[upEdge'[q]] > 0
                     /\ ~neutral(q)' => upEdge'[q] # NotAnEdge
      BY SMTT("r10") DEF UpInvX
  <2>0. /\ upEdge[q] # NotAnEdge => /\ upEdge[q] \in InEdges(q)
                                    /\ rcvdUnacked[upEdge[q]] > 0
        /\ ~neutral(q) => upEdge[q] # NotAnEdge
      BY <1>c, SMTT("r10") DEF UpInvX
  <2>1. CASE q # p
    <3>1. upEdge'[q] = upEdge[q] BY <1>7, <2>1, SMTT("r10")
    <3>2. upEdge[q] # NotAnEdge => rcvdUnacked'[upEdge[q]] > 0
      <4> SUFFICES ASSUME upEdge[q] # NotAnEdge PROVE rcvdUnacked'[upEdge[q]] > 0
          BY SMTT("r10")
      <4>1. upEdge[q] \in Edges /\ rcvdUnacked[upEdge[q]] > 0 BY <2>0, SMTT("r10") DEF InEdges
      <4>2. rcvdUnacked[upEdge[q]] \in Nat BY <4>1, <1>a, SMTT("r10") DEF TypeOKX
      <4>3. rcvdUnacked'[upEdge[q]] = IF upEdge[q] = e THEN rcvdUnacked[upEdge[q]] + 1
                                                       ELSE rcvdUnacked[upEdge[q]]
          BY <4>1, <1>5, SMTT("r10")
      <4>. QED BY <4>1, <4>2, <4>3, SMTT("r10")
    <3>3. \A x \in InEdges(q) : rcvdUnacked'[x] = rcvdUnacked[x]
         BY <1>5, <1>3, <2>1, SMTT("r10") DEF InEdges
    <3>4. active'[q] = active[q] BY <1>6, <2>1, SMTT("r10")
    <3>5. neutral(q)' <=> neutral(q)
         BY <3>3, <3>4, <1>2, SMTT("r10") DEF neutral
    <3>. QED BY <3>1, <3>2, <3>5, <2>0, SMTT("r10")
  <2>2. CASE q = p
    <3>1. CASE neutral(p)
      <4>1. upEdge'[p] = e BY <1>7, <3>1, <1>3, SMTT("r10")
      <4>2. rcvdUnacked'[e] > 0
        <5>1. rcvdUnacked'[e] = rcvdUnacked[e] + 1 BY <1>5, <1>3, SMTT("r10")
        <5>2. rcvdUnacked[e] \in Nat BY <1>3, <1>a, SMTT("r10") DEF TypeOKX
        <5>. QED BY <5>1, <5>2, SMTT("r10")
      <4>. QED BY <4>1, <4>2, <2>2, <1>3, SMTT("r10")
    <3>2. CASE ~neutral(p)
      <4>1. upEdge'[p] = upEdge[p] BY <1>7, <3>2, <1>3, SMTT("r10")
      <4>2. upEdge[p] # NotAnEdge /\ upEdge[p] \in InEdges(p) /\ rcvdUnacked[upEdge[p]] > 0
           BY <3>2, <2>0, <2>2, SMTT("r10")
      <4>3. upEdge[p] \in Edges BY <4>2, SMTT("r10") DEF InEdges
      <4>4. rcvdUnacked'[upEdge[p]] > 0
        <5>1. rcvdUnacked[upEdge[p]] \in Nat BY <4>3, <1>a, SMTT("r10") DEF TypeOKX
        <5>. QED BY <5>1, <4>2, <4>3, <1>5, SMTT("r10")
      <4>. QED BY <4>1, <4>2, <4>4, <2>2, SMTT("r10")
    <3>. QED BY <3>1, <3>2, SMTT("r10")
  <2>. QED BY <2>1, <2>2, SMTT("r10")
<1>11. DepthInvX'
  <2>1. CASE neutral(p)
    <3> DEFINE dep2 == [dep EXCEPT ![p] = dep[e[1]] + 1]
    <3>1. dep2 \in [Procs -> Nat] BY <1>3, SMTT("r10")
    <3>2. \A q \in Procs : dep2[q] = IF q = p THEN dep[e[1]] + 1 ELSE dep[q] BY <1>3, SMTT("r10")
    <3>3. DepthOKX(dep2, upEdge')
      <4> SUFFICES ASSUME NEW q \in Procs \ {Leader}, upEdge'[q] # NotAnEdge
                   PROVE dep2[upEdge'[q][1]] < dep2[q]
          BY SMTT("r10") DEF DepthOKX
      <4>1. CASE q = p
        <5>1. upEdge'[p] = e BY <1>7, <2>1, <1>3, SMTT("r10")
        <5>2. dep2[e[1]] = dep[e[1]] /\ dep2[p] = dep[e[1]] + 1 BY <3>2, <1>3, SMTT("r10")
        <5>3. dep[e[1]] \in Nat BY <1>3, SMTT("r10")
        <5>. QED BY <5>1, <5>2, <5>3, <4>1, SMTT("r10")
      <4>2. CASE q # p
        <5>1. upEdge'[q] = upEdge[q] BY <1>7, <4>2, SMTT("r10")
        <5>2. upEdge[q] # NotAnEdge BY <5>1, SMTT("r10")
        <5>3. upEdge[q][1] \in Procs /\ ~neutral(upEdge[q][1])
            BY <5>2, ParentActiveX, <1>a, <1>b, <1>c, SMTT("r10")
        <5>4. upEdge[q][1] # p BY <5>3, <2>1, SMTT("r10")
        <5>5. dep[upEdge[q][1]] < dep[q] BY <5>2, <1>d, SMTT("r10") DEF DepthOKX
        <5>6. dep2[upEdge[q][1]] = dep[upEdge[q][1]] /\ dep2[q] = dep[q] BY <3>2, <5>3, <5>4, <4>2, SMTT("r10")
        <5>. QED BY <5>1, <5>5, <5>6, SMTT("r10")
      <4>. QED BY <4>1, <4>2, SMTT("r10")
    <3> HIDE DEF dep2
    <3>. QED BY <3>1, <3>3, SMTT("r10") DEF DepthInvX
  <2>2. CASE ~neutral(p)
    <3>1. upEdge' = upEdge BY <1>1, <2>2, SMTT("r10")
    <3>2. DepthOKX(dep, upEdge') BY <3>1, <1>d, SMTT("r10")
    <3>. QED BY <3>2, SMTT("r10") DEF DepthInvX
  <2>. QED BY <2>1, <2>2, SMTT("r10")
<1>. QED BY <1>8, <1>9, <1>10, <1>11, SMTT("r10") DEF InvX

LEMMA RcvAckStepX ==
  ASSUME InvX, NEW p \in Procs, RcvAck(p)
  PROVE  InvX'
<1>. USE EdgeBasicsX
<1>a. TypeOKX BY SMTT("r10") DEF InvX
<1>b. CountersX BY SMTT("r10") DEF InvX
<1>c. UpInvX BY SMTT("r10") DEF InvX
<1>d. PICK dep \in [Procs -> Nat] : DepthOKX(dep, upEdge) BY SMTT("r10") DEF InvX, DepthInvX
<1>1. PICK e \in OutEdges(p) : /\ acks[e] > 0
                                /\ acks' = [acks EXCEPT ![e] = @ - 1]
                                /\ sentUnacked' = [sentUnacked EXCEPT ![e] = @ - 1]
                                /\ UNCHANGED <<active, msgs, rcvdUnacked, upEdge>>
      BY SMTT("r10") DEF RcvAck
<1>2. active' = active /\ msgs' = msgs /\ rcvdUnacked' = rcvdUnacked /\ upEdge' = upEdge
      BY <1>1, SMTT("r10")
<1>3. e \in Edges /\ e[1] = p BY SMTT("r10") DEF OutEdges
<1>4. sentUnacked[e] > 0
  <2>1. sentUnacked[e] = rcvdUnacked[e] + acks[e] + msgs[e] BY <1>3, <1>b, SMTT("r10") DEF CountersX
  <2>2. rcvdUnacked[e] \in Nat /\ acks[e] \in Nat /\ msgs[e] \in Nat BY <1>3, <1>a, SMTT("r10") DEF TypeOKX
  <2>. QED BY <2>1, <2>2, <1>1, SMTT("r10")
<1>5. \A x \in Edges : sentUnacked'[x] = IF x = e THEN sentUnacked[x] - 1 ELSE sentUnacked[x]
      BY <1>1, <1>3, <1>a, SMTT("r10") DEF TypeOKX
<1>6. \A x \in Edges : acks'[x] = IF x = e THEN acks[x] - 1 ELSE acks[x]
      BY <1>1, <1>3, <1>a, SMTT("r10") DEF TypeOKX
<1>7. TypeOKX'
  <2>1. sentUnacked' \in [Edges -> Nat]
    <3>1. sentUnacked \in [Edges -> Nat] BY <1>a, SMTT("r10") DEF TypeOKX
    <3>2. sentUnacked' = [sentUnacked EXCEPT ![e] = @ - 1] BY <1>1, SMTT("r10")
    <3>. QED BY <3>1, <3>2, <1>3, <1>4, SMTT("r10")
  <2>2. acks' \in [Edges -> Nat]
    <3>1. acks \in [Edges -> Nat] BY <1>a, SMTT("r10") DEF TypeOKX
    <3>2. acks[e] > 0 /\ acks' = [acks EXCEPT ![e] = @ - 1] BY <1>1, SMTT("r10")
    <3>. QED BY <3>1, <3>2, <1>3, SMTT("r10")
  <2>. QED BY <2>1, <2>2, <1>2, <1>a, SMTT("r10") DEF TypeOKX
<1>8. CountersX'
  <2> SUFFICES ASSUME NEW x \in Edges
               PROVE sentUnacked'[x] = rcvdUnacked'[x] + acks'[x] + msgs'[x]
      BY SMTT("r10") DEF CountersX
  <2>1. sentUnacked[x] = rcvdUnacked[x] + acks[x] + msgs[x] BY <1>b, SMTT("r10") DEF CountersX
  <2>2. /\ rcvdUnacked[x] \in Nat /\ acks[x] \in Nat
        /\ msgs[x] \in Nat /\ sentUnacked[x] \in Nat
        BY <1>a, SMTT("r10") DEF TypeOKX
  <2>3. CASE x = e
    <3>1. sentUnacked'[x] = sentUnacked[x] - 1 /\ acks'[x] = acks[x] - 1 BY <2>3, <1>5, <1>6, SMTT("r10")
    <3>. QED BY <3>1, <2>1, <2>2, <1>2, SMTT("r10")
  <2>4. CASE x # e
    <3>1. sentUnacked'[x] = sentUnacked[x] /\ acks'[x] = acks[x] BY <2>4, <1>5, <1>6, SMTT("r10")
    <3>. QED BY <3>1, <2>1, <1>2, SMTT("r10")
  <2>. QED BY <2>3, <2>4, SMTT("r10")
<1>9. UpInvX'
  <2> SUFFICES ASSUME NEW q \in Procs \ {Leader}
               PROVE /\ upEdge'[q] # NotAnEdge => /\ upEdge'[q] \in InEdges(q)
                                                  /\ rcvdUnacked'[upEdge'[q]] > 0
                     /\ ~neutral(q)' => upEdge'[q] # NotAnEdge
      BY SMTT("r10") DEF UpInvX
  <2>0. /\ upEdge[q] # NotAnEdge => /\ upEdge[q] \in InEdges(q)
                                    /\ rcvdUnacked[upEdge[q]] > 0
        /\ ~neutral(q) => upEdge[q] # NotAnEdge
      BY <1>c, SMTT("r10") DEF UpInvX
  <2>1. neutral(q) => neutral(q)'
    <3>1. \A x \in OutEdges(q) : sentUnacked[x] = 0 => sentUnacked'[x] = 0
        BY <1>5, <1>4, SMTT("r10") DEF OutEdges
    <3>. QED BY <3>1, <1>2, SMTT("r10") DEF neutral
  <2>. QED BY <2>0, <2>1, <1>2, SMTT("r10")
<1>10. DepthOKX(dep, upEdge') BY <1>2, <1>d, SMTT("r10")
<1>. QED BY <1>7, <1>8, <1>9, <1>10, SMTT("r10") DEF InvX, DepthInvX

LEMMA IdleStepX ==
  ASSUME InvX, NEW p \in Procs, Idle(p)
  PROVE  InvX'
<1>a. TypeOKX BY SMTT("r10") DEF InvX
<1>b. CountersX BY SMTT("r10") DEF InvX
<1>c. UpInvX BY SMTT("r10") DEF InvX
<1>d. PICK dep \in [Procs -> Nat] : DepthOKX(dep, upEdge) BY SMTT("r10") DEF InvX, DepthInvX
<1>1. active[p] /\ active' = [active EXCEPT ![p] = FALSE]
      BY SMTT("r10") DEF Idle
<1>2. /\ msgs' = msgs /\ acks' = acks /\ sentUnacked' = sentUnacked
      /\ rcvdUnacked' = rcvdUnacked /\ upEdge' = upEdge
      BY SMTT("r10") DEF Idle
<1>3. \A q \in Procs : active'[q] = IF q = p THEN FALSE ELSE active[q]
      BY <1>1, <1>a, SMTT("r10") DEF TypeOKX
<1>4. TypeOKX'
  <2>1. active' \in [Procs -> BOOLEAN] BY <1>1, <1>a, SMTT("r10") DEF TypeOKX
  <2>. QED BY <2>1, <1>2, <1>a, SMTT("r10") DEF TypeOKX
<1>5. CountersX' BY <1>2, <1>b, SMTT("r10") DEF CountersX
<1>6. UpInvX'
  <2> SUFFICES ASSUME NEW q \in Procs \ {Leader}
               PROVE /\ upEdge'[q] # NotAnEdge => /\ upEdge'[q] \in InEdges(q)
                                                  /\ rcvdUnacked'[upEdge'[q]] > 0
                     /\ ~neutral(q)' => upEdge'[q] # NotAnEdge
      BY SMTT("r10") DEF UpInvX
  <2>0. /\ upEdge[q] # NotAnEdge => /\ upEdge[q] \in InEdges(q)
                                    /\ rcvdUnacked[upEdge[q]] > 0
        /\ ~neutral(q) => upEdge[q] # NotAnEdge
      BY <1>c, SMTT("r10") DEF UpInvX
  <2>1. CASE q = p
    <3>1. ~neutral(p) BY <1>1, SMTT("r10") DEF neutral
    <3>. QED BY <3>1, <2>1, <2>0, <1>2, SMTT("r10")
  <2>2. CASE q # p
    <3>1. active'[q] = active[q] BY <1>3, <2>2, SMTT("r10")
    <3>2. neutral(q)' <=> neutral(q) BY <3>1, <1>2, SMTT("r10") DEF neutral
    <3>. QED BY <3>2, <2>0, <1>2, SMTT("r10")
  <2>. QED BY <2>1, <2>2, SMTT("r10")
<1>7. DepthOKX(dep, upEdge') BY <1>2, <1>d, SMTT("r10")
<1>. QED BY <1>4, <1>5, <1>6, <1>7, SMTT("r10") DEF InvX, DepthInvX

LEMMA NextInvX == InvX /\ [Next]_vars => InvX'
<1> SUFFICES ASSUME InvX, [Next]_vars PROVE InvX' BY SMTT("r10")
<1>1. CASE UNCHANGED vars BY <1>1, StutterStepX, SMTT("r10")
<1>2. CASE Next
  <2>1. PICK p \in Procs : SendMsg(p) \/ SendAck(p) \/ RcvMsg(p) \/ RcvAck(p) \/ Idle(p)
      BY <1>2, SMTT("r10") DEF Next
  <2>. QED BY <2>1, SendMsgStepX, SendAckStepX, RcvMsgStepX, RcvAckStepX, IdleStepX, SMTT("r10")
<1>. QED BY <1>1, <1>2, SMTT("r10")
\* END AGENT HELPERS

THEOREM Safety == Spec => []DT1Inv
\* BEGIN AGENT PROOF tlaplus_examples_ewd687a/EWD687a_proof_Safety.tla
<1>1. Init => InvX BY InitInvX, SMTT("r10")
<1>2. InvX /\ [Next]_vars => InvX' BY NextInvX, SMTT("r10")
<1>3. InvX => DT1Inv BY InvDT1X, SMTT("r10")
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_ewd687a/EWD687a_proof_Safety.tla
====
