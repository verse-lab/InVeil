---------------------------- MODULE MC_n3t0f0 ----------------------------
(* Not upstream: a TLC instance of ../Ben_or83.tla for the InVeil port
   (see ../../PORTING_NOTES.md). The validation profile instance (instance.toml, Validate.check.lean). *)
EXTENDS Ben_or83

MCN == 3
MCT == 0
MCF == 0
MCCorrect == {"r0", "r1", "r2"}
MCFaulty == {}
MCRounds == 1..2
========================================================================
