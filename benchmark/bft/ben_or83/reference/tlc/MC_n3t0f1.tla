---------------------------- MODULE MC_n3t0f1 ----------------------------
(* Not upstream: a TLC instance of ../Ben_or83.tla for the InVeil port
   (see ../../PORTING_NOTES.md). F > T: violates AgreementInv (the reason for the port's F <= T assumption). *)
EXTENDS Ben_or83

MCN == 3
MCT == 0
MCF == 1
MCCorrect == {"r0", "r1"}
MCFaulty == {"r2"}
MCRounds == 1..2
========================================================================
