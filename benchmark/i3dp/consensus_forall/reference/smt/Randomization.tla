---------------------------- MODULE Randomization ----------------------------
(*
 * Not upstream: written for the InVeil port (see ../../PORTING_NOTES.md).
 * tlapm does not ship TLC's Randomization module, which consensus_forall.tla
 * EXTENDS. The source uses it only in TypeOKRandom, which no goal of the SMT
 * comparison in ../../smt.toml mentions. This stub declares the operator so
 * that tlapm can load the source; TLC uses its own module.
 *)
RandomSubset(k, S) == CHOOSE T \in SUBSET S : TRUE
==============================================================================
