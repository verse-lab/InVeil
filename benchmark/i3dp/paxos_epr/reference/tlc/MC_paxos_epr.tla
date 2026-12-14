--------------------------- MODULE MC_paxos_epr ---------------------------
(* Not upstream. Reproduces the two defects of Endive's paxos_epr.tla, which is
   why the port follows mypyvy's paxos_epr.pyv instead (see ../SOURCE.md and
   ../../PORTING_NOTES.md). Round (Nat) is overridden by 0..MaxRound.

   Next is the source's: Decide never fires, because Next calls
   Decide(n,v,r,Q) while the definition is Decide(n,r,v,Q).
   NextFixed is Next with Decide called as Decide(n,r,v,Q); with it, TLC
   violates Safety (MC_n3v2r1.cfg), because no action writes left_rnd. *)
EXTENDS paxos_epr, TLC

CONSTANT MaxRound

MCRound == 0..MaxRound

NextFixed ==
    \/ \E b \in Round : Send1a(b)
    \/ \E n \in Node, r \in Round : JoinRound(n, r)
    \/ \E r \in Round, Q \in Quorum : Propose(r,Q)
    \/ \E n \in Node, v \in Value, r \in Round : CastVote(n,v,r)
    \/ \E n \in Node, v \in Value, r \in Round, Q \in Quorum : Decide(n,r,v,Q)
=============================================================================
