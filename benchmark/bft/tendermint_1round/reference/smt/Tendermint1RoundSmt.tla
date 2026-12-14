------------------------- MODULE Tendermint1RoundSmt -------------------------
(* Written for the InVeil port; not part of the upstream benchmark. It supplies
   the premises of the TLAPS side of the SMT comparison (smt.toml): the sorts
   the Veil model gives the constants and the state variables, and a name for
   the upstream's unnamed ASSUME, so that BY ONLY can cite it. *)
EXTENDS Tendermint_1round_safety, TLAPS

\* Veil declares N, T and F as Int.
ASSUME ConstantsInt == N \in Int /\ T \in Int /\ F \in Int

\* The upstream ASSUME, restated verbatim under a name: tlapm 1.6.0-pre does not
\* put the upstream's unnamed ASSUME in the obligations of this module, even
\* for OBVIOUS, and BY ONLY can cite only a named fact.
ASSUME NTF == N = 3 * T + 1 /\ F <= T /\ F >= 0

\* Veil's field sorts: every counter is an Int.
TypeOK ==
  /\ counters \in [Locs -> Int]
  /\ nproposals \in [Values -> Int]
  /\ nprevotes \in [ValuesExt -> Int]
  /\ nprecommits \in [ValuesExt -> Int]
================================================================================
