------------------------- MODULE MC_defect_trace  -------------------------
(***************************************************************************)
(* Not upstream: evidence of the receive defect. Run with MCOwnDelivery =  *)
(* FALSE on DAGRiderSpecification.receive-defect.tla (the spec before the  *)
(* receive repair), SPEC=... in run.sh. TLC follows the schedule Sched, one *)
(* MCNext disjunct per step, arguments fixed. The schedule is the best case *)
(* without own delivery: p2 and p3 add only each other's vertices, p1 adds *)
(* both, so p3's round-4 vertex would reach p2's round-1 vertex (wave 1's  *)
(* leader) through p2 r3 and p3 r2, and p1 would decide wave 1 at step 58. *)
(* It stops at step 20, A(p2, p3, 2): p3's round-2 vertex cites p2's       *)
(* round-1 vertex, which p2 never received, so p2's AddVertexTn guard      *)
(* rejects it.                                                             *)
(***************************************************************************)
EXTENDS MC_dagrider

CONSTANTS p1, p2, p3
VARIABLE k

P(p) == [a |-> "Propose", p |-> p]
N(p) == [a |-> "NextRound", p |-> p]
R(p, q, r) == [a |-> "Receive", p |-> p, q |-> q, r |-> r]
A(p, q, r) == [a |-> "Add", p |-> p, q |-> q, r |-> r]

Round(r) ==
   << P(p2), N(p2), P(p3), N(p3),
      R(p2, p3, r), A(p2, p3, r), R(p3, p2, r), A(p3, p2, r),
      P(p1), N(p1),
      R(p1, p2, r), A(p1, p2, r), R(p1, p3, r), A(p1, p3, r) >>

Sched == Round(1) \o Round(2) \o Round(3) \o Round(4) \o << P(p1), N(p1) >>

Step(s) ==
   CASE s.a = "Propose" -> \E b \in BlockSet : UNCHANGED LCVars /\ ProposeTn(s.p, b)
     [] s.a = "NextRound" -> MCKeepNextRound(s.p) /\ NextRoundTn(s.p)
     [] s.a = "Receive" ->
          \E m \in broadcastNetwork[s.p] :
             /\ m.sender = s.q /\ m.inRound = s.r /\ m.vertex \in VertexSet
             /\ m.sender \in MCSenders(s.p)
             /\ UNCHANGED LCVars
             /\ ReceiveVertexTn(s.p, m.sender, m.inRound, m.vertex)
     [] s.a = "Add" ->
          \E v \in buffer[s.p] :
             /\ v.source = s.q /\ v.round = s.r /\ v \in VertexSet
             /\ MCKeepAdd(s.p, v) /\ AddVertexTn(s.p, v)

TInit == Init /\ k = 0
TNext == k < Len(Sched) /\ MCDomain(Sched[k+1].p) /\ Step(Sched[k+1]) /\ k' = k + 1
=============================================================================
