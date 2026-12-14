---------------------------- MODULE MC_n6t1f1 ----------------------------
(* Not upstream: a TLC instance of ../Ben_or83.tla for the InVeil port
   (see ../../PORTING_NOTES.md). The upstream MC_n6t1f1 sizes with ROUNDS = 1..2 (upstream: 1..3); depth-bounded parity. *)
EXTENDS Ben_or83

MCN == 6
MCT == 1
MCF == 1
MCCorrect == {"r0", "r1", "r2", "r3", "r4"}
MCFaulty == {"r5"}
MCRounds == 1..2
========================================================================
