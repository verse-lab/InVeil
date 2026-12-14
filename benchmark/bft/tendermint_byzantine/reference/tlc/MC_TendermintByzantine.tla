------------------------- MODULE MC_TendermintByzantine -------------------------
(* Not upstream. A deterministic TLC harness for TendermintByzantine.tla's own
   Spec (Init, Next with the full FaultyStep), as the Veil port in
   ../../TendermintByzantine.lean translates it (see ../../PORTING_NOTES.md).

   Upstream's TendermintByzantineMC.tla checks a restricted MCNext (faulty
   messages only at round 0) with value symmetry, so its state counts are not
   those of Next. This harness keeps Next and bounds the rounds instead:
   Nat (hence Rounds) is overridden by 0..MaxRound, which bounds every
   r \in Rounds and the round fields of FaultyStep's messages, and the state
   constraint RoundBound drops a successor in which an honest validator
   reaches round MaxRound + 1 (AdvanceRound computes round[p] + 1, which the
   override does not limit).

   The quorums are the cardinality-defined ones of the intended instantiation
   (upstream's MC: ByzQuorum = sets of >= 2f+1, WeakQuorum = sets of >= f+1):
   ByzSize and WeakSize. Proposer alternates between P0 (even rounds) and P1
   (odd rounds). *)
EXTENDS TendermintByzantine, FiniteSets, TLC

CONSTANTS MaxRound, ByzSize, WeakSize, P0, P1, ValidSet

MCNat == 0..MaxRound
MCProposer == [r \in MCNat |-> IF r % 2 = 0 THEN P0 ELSE P1]
MCByzQuorum == {S \in SUBSET Validators : Cardinality(S) >= ByzSize}
MCWeakQuorum == {S \in SUBSET Validators : Cardinality(S) >= WeakSize}
MCValid(v) == v \in ValidSet

RoundBound == \A p \in Honest : round[p] <= MaxRound
=============================================================================
