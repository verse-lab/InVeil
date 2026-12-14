------------------------------ MODULE MC_n4f0r1v1 ------------------------------
(* Not upstream. A TLC instance of TendermintAcc_004_draft: N = 4, T = 1,
   Corr = {"c0", "c1", "c2", "c3"}, Faulty = {}, ValidValues = {"v0"}, InvalidValues = {},
   MaxRound = 1.

   Upstream (MC_n4_f1.tla and friends) leaves Proposer arbitrary and lets
   Apalache choose it (ConstInit == Proposer \in [Rounds -> AllProcs]). TLC
   needs a fixed function; this one is correct processes c0 and c1 (round-robin over the correct ones).

   One valid value, as in the first version of this port: with two, MaxRound = 1
   has a million initial states once a process is faulty, and this instance's
   point is to reach the actions that need a second round (UponQuorumOfPrecommitsAny,
   OnRoundCatchup, UponProposalInProposeAndPrevote). It does not close here. *)
EXTENDS TendermintAcc_004_draft

MC_Corr == {"c0", "c1", "c2", "c3"}
MC_Faulty == {}
MC_ValidValues == {"v0"}
MC_InvalidValues == {}
MC_Proposer == [r \in 0..1 |-> IF r = 0 THEN "c0" ELSE "c1"]
=============================================================================
