------------------------ MODULE MC_TendermintPartialSync ------------------------
(* Not upstream. A deterministic TLC harness for the safety part of
   TendermintPartialSync.tla: its Init and Next (with FaultyStep), checked
   for the invariants Agreement and Validity, as the Veil port in
   ../../TendermintPartialSync.lean translates it (see ../../PORTING_NOTES.md).

   Upstream's TendermintPartialSyncMC.tla checks the liveness spec MCLiveSpec,
   whose next-state relation drops FaultyStep, with one value, so its state
   counts are not those of Next. This harness keeps Next and bounds it:
   - Rounds <- MCRounds (0..MaxRound) bounds every r \in Rounds and the round
     fields of Message, so sentTime's domain is finite;
   - Nat <- MCNat (0..NatMax) gives the ASSUMEs on f, Delta, GST and the
     timeouts, and Proposer \in [Nat -> Validators], a finite Nat; NatMax is at
     least each of them and MaxRound;
   - the state constraint RoundBound drops a successor in which an honest
     validator reaches round MaxRound + 1 (OnTimeoutPrecommit computes
     round[p] + 1, which the override does not limit);
   - the state constraint ClockBound drops a successor whose clock exceeds
     MaxTime. Each cfg sets MaxTime above the largest clock value reachable
     under RoundBound, so the constraint never binds; ClockBound is checked as
     an invariant of the same cfg in a separate run (see the notes).
   Proposer alternates between P0 (even rounds) and P1 (odd rounds). *)
EXTENDS TendermintPartialSync, TLC

CONSTANTS MaxRound, NatMax, MaxTime, P0, P1, ValidSet

MCNat == 0..NatMax
MCRounds == 0..MaxRound
MCProposer == [r \in MCNat |-> IF r % 2 = 0 THEN P0 ELSE P1]
MCValid(v) == v \in ValidSet

RoundBound == \A p \in Honest : round[p] <= MaxRound
ClockBound == now <= MaxTime
=============================================================================
