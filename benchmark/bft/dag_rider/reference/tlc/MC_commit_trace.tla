------------------------- MODULE MC_commit_trace -------------------------
(***************************************************************************)
(* Not upstream: a commit witness on the repaired spec. TLC follows the    *)
(* schedule Sched, one MCNext disjunct per step, arguments fixed; NoCommit *)
(* is expected to be violated at the last step (p1 decides wave 1). In     *)
(* each round every process proposes and moves on, then every process     *)
(* receives and adds every vertex of the round, its own included.          *)
(***************************************************************************)
EXTENDS MC_dagrider

CONSTANTS p1, p2, p3
VARIABLE k

P(p) == [a |-> "Propose", p |-> p]
N(p) == [a |-> "NextRound", p |-> p]
R(p, q, r) == [a |-> "Receive", p |-> p, q |-> q, r |-> r]
A(p, q, r) == [a |-> "Add", p |-> p, q |-> q, r |-> r]

Deliver(p, r) == << R(p, p1, r), A(p, p1, r), R(p, p2, r), A(p, p2, r), R(p, p3, r), A(p, p3, r) >>

Round(r) ==
   << P(p1), N(p1), P(p2), N(p2), P(p3), N(p3) >> \o Deliver(p1, r) \o Deliver(p2, r) \o Deliver(p3, r)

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
