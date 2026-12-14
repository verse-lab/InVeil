------------------------ MODULE TendermintByzantineSmt ------------------------
(*
 * Not upstream: written for the InVeil port (see ../../PORTING_NOTES.md).
 * States the port's round bound, and the facts that the
 * Veil model's sorts give for free, for the TLAPS side of the SMT comparison
 * in ../../smt.toml. It adds nothing about reachable states.
 *)
EXTENDS TendermintByzantine, Integers

\* The bound on Rounds (TLC's Nat <- 0..MaxRound); the Veil constant MaxRound.
CONSTANT MaxRound

\* Not in the source: [MaxRound_nonneg].
ASSUME Added == MaxRound \in Int /\ MaxRound >= 0

\* Sorts of the Veil constants: Faulty and the quorums are sets of validators,
\* Proposer maps rounds to validators, and nil is outside Values.
ASSUME ConstantSorts ==
  /\ Faulty \subseteq Validators
  /\ ByzQuorum \subseteq SUBSET Validators
  /\ WeakQuorum \subseteq SUBSET Validators
  /\ \A r \in Nat : Proposer[r] \in Validators
  /\ nil \notin Values

\* Sorts of the Veil state: functions on Honest (rounds as Int), and the
\* messages of sent stored by their fields, with round fields in -1..MaxRound
\* (the index sort rnd) and values in ValuesOrNil (the sort value).
BoundedMessage ==
       [type : {"Proposal"}, sender : Validators, round : -1..MaxRound, value : ValuesOrNil,
        validRound : -1..MaxRound]
  \cup [type : {"Prevote"}, sender : Validators, round : -1..MaxRound, valueID : ValuesOrNil]
  \cup [type : {"Precommit"}, sender : Validators, round : -1..MaxRound, valueID : ValuesOrNil]

StateSorts ==
  /\ round    \in [Honest -> Int]
  /\ step     \in [Honest -> Step]
  /\ locked   \in [Honest -> [value : ValuesOrNil, round : Int]]
  /\ valid    \in [Honest -> [value : ValuesOrNil, round : Int]]
  /\ decision \in [Honest -> ValuesOrNil]
  /\ sent     \subseteq BoundedMessage

\* The actions that can leave the bound, restricted to it as the Veil model
\* and the TLC harness's constraint do: an honest round stays at most
\* MaxRound, and a faulty message's rounds at most MaxRound.
AdvanceRoundB(p) == AdvanceRound(p) /\ round'[p] <= MaxRound
SkipRoundB(p) == SkipRound(p) /\ round'[p] <= MaxRound
FaultyStepB(p) == FaultyStep(p) /\ sent' \subseteq BoundedMessage
===============================================================================
