----------------------- MODULE TendermintPartialSyncSmt -----------------------
(*
 * Not upstream: written for the InVeil port (see ../../PORTING_NOTES.md).
 * States the port's round bound, and the facts that the
 * Veil model's sorts give for free, for the TLAPS side of the SMT comparison
 * in ../../smt.toml. It adds nothing about reachable states.
 *)
EXTENDS TendermintPartialSync, Integers

\* The bound on Rounds (the TLC harness's Rounds <- 0..MaxRound); the Veil constant MaxRound.
CONSTANT MaxRound

\* Not in the source: [MaxRound_nonneg].
ASSUME Added == MaxRound \in Int /\ MaxRound >= 0

\* Sorts of the Veil constants: Proposer maps rounds to validators, and nil is
\* outside Values.
ASSUME ConstantSorts ==
  /\ \A r \in Nat : Proposer[r] \in Validators
  /\ nil \notin Values

\* The messages the Veil state stores: round fields in -1..MaxRound (the index
\* sort rnd) and values in ValuesOrNil (the sort value).
BoundedMessage ==
       [type : {"Proposal"}, sender : Validators, round : -1..MaxRound, value : ValuesOrNil,
        validRound : -1..MaxRound]
  \cup [type : {"Prevote"}, sender : Validators, round : -1..MaxRound, valueID : ValuesOrNil]
  \cup [type : {"Precommit"}, sender : Validators, round : -1..MaxRound, valueID : ValuesOrNil]

\* Sorts of the Veil state: functions on Honest (rounds, times and deadlines as
\* Int), sentTime an Int on Message that is OFF off BoundedMessage, and received
\* sets of BoundedMessage.
StateSorts ==
  /\ round    \in [Honest -> Int]
  /\ step     \in [Honest -> Step]
  /\ locked   \in [Honest -> [value : ValuesOrNil, round : Int]]
  /\ valid    \in [Honest -> [value : ValuesOrNil, round : Int]]
  /\ decision \in [Honest -> ValuesOrNil]
  /\ sentTime \in [Message -> Int]
  /\ \A m \in Message \ BoundedMessage : sentTime[m] = OFF
  /\ rcvd     \in [Honest -> SUBSET BoundedMessage]
  /\ timer    \in [Honest -> [TimerType -> Int]]
  /\ now      \in Int
  /\ enteredAt    \in [Honest -> [Rounds -> Int]]
  /\ decidedRound \in [Honest -> Int]

\* The actions that can leave the bound, restricted to it as the Veil model
\* and the TLC harness's constraint do: an honest round stays at most
\* MaxRound, and a faulty message's rounds at most MaxRound.
OnTimeoutPrecommitB(p) == OnTimeoutPrecommit(p) /\ round'[p] <= MaxRound
SkipRoundB(p, r) == SkipRound(p, r) /\ r <= MaxRound
FaultyStepB(p) == FaultyStep(p) /\ sent' \subseteq BoundedMessage
===============================================================================
