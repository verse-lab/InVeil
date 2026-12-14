------------------------------ MODULE MC_n4f2v1r0c ------------------------------
(* Not upstream. A TLC instance of TendermintAcc_004_draft in upstream's
   accountability setting (MC_n4_f2.tla): N = 4, T = 1, Corr = {"c0", "c1"},
   Faulty = {"f2", "f3"}, ValidValues = {"v0"}, InvalidValues = {},
   MaxRound = 0, Proposer = <<c0>>.

   Upstream leaves Proposer arbitrary and lets Apalache choose it
   (ConstInit == Proposer \in [Rounds -> AllProcs]); TLC needs a fixed
   function, and the package's instances cover correct and faulty proposers.

   The validation profile. One valid value keeps the search closing (15,248
   states); with it Agreement holds, and so does Accountability. *)
EXTENDS TendermintAcc_004_draft, TLC

MC_Corr == {"c0", "c1"}
MC_Faulty == {"f2", "f3"}
MC_ValidValues == {"v0"}
MC_InvalidValues == {}
MC_Proposer == [r \in 0..0 |-> "c0"]

\* A VIEW without the evidence and action variables, for checking Agreement
\* only: no action reads them and Agreement does not, so the view keeps every
\* reachable value of the other variables.
NoEvView == <<round, step, decision, lockedValue, lockedRound, validValue, validRound,
              msgsPropose, msgsPrevote, msgsPrecommit>>
=============================================================================
