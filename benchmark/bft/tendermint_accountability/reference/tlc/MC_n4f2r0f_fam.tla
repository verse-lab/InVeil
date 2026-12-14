------------------------------ MODULE MC_n4f2r0f_fam ------------------------------
(* Not upstream. A TLC instance of TendermintAcc_004_draft in upstream's
   accountability setting (MC_n4_f2.tla): N = 4, T = 1, Corr = {"c0", "c1"},
   Faulty = {"f2", "f3"}, ValidValues = {"v0", "v1"}, InvalidValues = {},
   MaxRound = 0, Proposer = <<f2>> (faulty).

   Upstream leaves Proposer arbitrary and lets Apalache choose it
   (ConstInit == Proposer \in [Rounds -> AllProcs]); TLC needs a fixed
   function, and the package's instances cover correct and faulty proposers.

   MCInit restricts the injected proposals to those of the round's proposer
   with validRound -1 (prevotes and precommits are any set, as in Init), so
   that the search reaches the faulty proposer's equivocation within a few
   minutes; MC_n4f2r0f.tla is the same instance with the source's full Init. *)
EXTENDS TendermintAcc_004_draft, TLC

MC_Corr == {"c0", "c1"}
MC_Faulty == {"f2", "f3"}
MC_ValidValues == {"v0", "v1"}
MC_InvalidValues == {}
MC_Proposer == [r \in 0..0 |-> "f2"]
\* Faulty proposals only by the round's proposer with no valid round.
PropFam == SUBSET {m \in AllFaultyProposals : m.src = Proposer[m.round] /\ m.validRound = -1}
PrevFam == SUBSET AllFaultyPrevotes
PrecFam == SUBSET AllFaultyPrecommits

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
