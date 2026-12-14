------------------------------ MODULE MC_n4f1r0c ------------------------------
(* Not upstream. A TLC instance of TendermintAcc_004_draft for the Agreement and
   Validity package: N = 4, T = 1, Corr = {"c0", "c1", "c2"}, Faulty = {"f3"},
   ValidValues = {"v0", "v1"}, InvalidValues = {}, MaxRound = 0,
   Proposer = <<c0>> (correct).

   Upstream (MC_n4_f1.tla and friends) leaves Proposer arbitrary and lets
   Apalache choose it (ConstInit == Proposer \in [Rounds -> AllProcs]). TLC
   needs a fixed function; the package's instances cover a correct and a
   faulty proposer at round 0. Two valid values, so that the faulty
   process can equivocate and Agreement is not trivially true; no invalid
   value, to keep the MaxRound = 0 search closing. *)
EXTENDS TendermintAcc_004_draft

MC_Corr == {"c0", "c1", "c2"}
MC_Faulty == {"f3"}
MC_ValidValues == {"v0", "v1"}
MC_InvalidValues == {}
MC_Proposer == [r \in 0..0 |-> "c0"]
=============================================================================
