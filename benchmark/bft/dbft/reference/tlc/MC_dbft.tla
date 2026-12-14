------------------------------- MODULE MC_dbft -------------------------------
(* Not upstream. A TLC harness for dbft.tla's safety part, as the Veil port in
   ../../Dbft.lean translates it (see ../../PORTING_NOTES.md): the source's
   Init and Next, its state constraint MaxViewConstraint (the launch model's
   "State constraint"), and the invariants InvTwoBlocksAccepted and
   InvFaultNodesCount. The constants are set by each MC_*.cfg; nothing is
   overridden. *)
EXTENDS dbft, TLC
=============================================================================
