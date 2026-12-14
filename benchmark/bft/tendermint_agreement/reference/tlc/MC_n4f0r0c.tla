------------------------------ MODULE MC_n4f0r0c ------------------------------
(* Not upstream. A TLC instance of TendermintAcc_004_draft for the Agreement and
   Validity package: N = 4, T = 1, Corr = {"c0", "c1", "c2", "c3"}, Faulty = {},
   ValidValues = {"v0", "v1"}, InvalidValues = {}, MaxRound = 0,
   Proposer = <<c0>> (correct).

   Upstream (MC_n4_f1.tla and friends) leaves Proposer arbitrary and lets
   Apalache choose it (ConstInit == Proposer \in [Rounds -> AllProcs]). TLC
   needs a fixed function. The validation profile's instance: with no faulty
   process the search closes (15,438 states), which no two-value instance
   with a faulty process does within reach of Veil here (MC_n4f1r0c has
   536,768 states). Two valid values, so that the proposer's choice matters;
   no invalid value. *)
EXTENDS TendermintAcc_004_draft

MC_Corr == {"c0", "c1", "c2", "c3"}
MC_Faulty == {}
MC_ValidValues == {"v0", "v1"}
MC_InvalidValues == {}
MC_Proposer == [r \in 0..0 |-> "c0"]
=============================================================================
