------------------------------ MODULE MC_n4f2r1fc ------------------------------
(* Not upstream. A TLC instance of TendermintAcc_004_draft in upstream's
   accountability setting (MC_n4_f2.tla): N = 4, T = 1, Corr = {"c0", "c1"},
   Faulty = {"f2", "f3"}, ValidValues = {"v0", "v1"}, InvalidValues = {},
   MaxRound = 1, Proposer = <<f2, c0>> (faulty, then correct).

   Upstream leaves Proposer arbitrary and lets Apalache choose it
   (ConstInit == Proposer \in [Rounds -> AllProcs]); TLC needs a fixed
   function, and the package's instances cover correct and faulty proposers.

   The full Init at MaxRound = 1 has 2^24 * 2^8 * 2^8 states, so MCInit
   restricts the injected messages: proposals by the round's proposer with
   validRound -1, prevotes and precommits of round 0 only. *)
EXTENDS TendermintAcc_004_draft, TLC

MC_Corr == {"c0", "c1"}
MC_Faulty == {"f2", "f3"}
MC_ValidValues == {"v0", "v1"}
MC_InvalidValues == {}
MC_Proposer == [r \in 0..1 |-> IF r = 0 THEN "f2" ELSE "c0"]
\* Faulty proposals only by the round's proposer with no valid round; faulty
\* prevotes and precommits of round 0 only.
PropFam == SUBSET {m \in AllFaultyProposals : m.src = Proposer[m.round] /\ m.validRound = -1}
PrevFam == SUBSET {m \in AllFaultyPrevotes : m.round = 0}
PrecFam == SUBSET {m \in AllFaultyPrecommits : m.round = 0}

\* Split a set of messages into the source's per-round functions.
Split(S) == [r \in Rounds |-> {m \in S : m.round = r}]

\* Init, restricted to a family of injected messages: every initial state of
\* MCInit is an initial state of the source's Init.
MCInit ==
  /\ msgsPropose \in {Split(S) : S \in PropFam}
  /\ msgsPrevote \in {Split(S) : S \in PrevFam}
  /\ msgsPrecommit \in {Split(S) : S \in PrecFam}
  /\ Init

\* A VIEW without the evidence and action variables, for checking Agreement
\* only: no action reads them and Agreement does not, so the view keeps every
\* reachable value of the other variables.
NoEvView == <<round, step, decision, lockedValue, lockedRound, validValue, validRound,
              msgsPropose, msgsPrevote, msgsPrecommit>>
=============================================================================
