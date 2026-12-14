---------------------------- MODULE MC_n6t1f1_silent ----------------------------
(* Not upstream: a TLC instance of ../Ben_or83.tla for the InVeil port
   (see ../../PORTING_NOTES.md). N = 6, T = 1, F = 1, ROUNDS = 1..2, with the faulty
   replica silent: the next-state relation is the source's CorrectStep alone (Next without
   FaultyStep). Its behaviors are a subset of the source's. It closes without symmetry and
   reaches Step2's Q2 branch, Step3's coin branch and Step3's blocked case (r + 1 \notin ROUNDS),
   which the profile instance (N = 3, T = 0, F = 0) does not. The Veil side is the port with
   FaultyStep removed (a scratch copy; see PORTING_NOTES.md). *)
EXTENDS Ben_or83

MCN == 6
MCT == 1
MCF == 1
MCCorrect == {"r0", "r1", "r2", "r3", "r4"}
MCFaulty == {"r5"}
MCRounds == 1..2
NextSilent == CorrectStep
========================================================================
