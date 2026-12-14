------------------------------ MODULE MC_pbft ------------------------------
(* Not upstream. A deterministic TLC harness for pbft.tla's SpecByz (NextByz:
   every replica's Next and every Byzantine replica's Inject* actions), as the
   Veil port in ../../Pbft.lean translates it (see ../../PORTING_NOTES.md).

   Upstream's MCpbft.tla injects Byzantine messages through randomized Sim*
   actions; this harness uses the source's actions unchanged and bounds the
   infinite sets instead: Tstamps (hence SeqNums and Results) is 1..MaxT and
   Views is 0..MaxView. ViewChange and NewView compute views[i] + 1, which the
   bound on Views does not limit, so the state constraint ViewBound keeps every
   view in 0..MaxView; TLC drops a successor that violates it. *)
EXTENDS pbft, TLC

CONSTANTS MaxT, MaxView

MCTstamps == 1..MaxT
MCViews == 0..MaxView

ViewBound ==
    /\ \A i \in R : views[i] <= MaxView
    /\ \A m \in msgs.viewchange : m.v <= MaxView
=============================================================================
