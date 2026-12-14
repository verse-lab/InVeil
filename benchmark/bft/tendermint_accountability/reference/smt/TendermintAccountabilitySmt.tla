--------------------------- MODULE TendermintAccountabilitySmt ---------------------------
(*
 * Not upstream: written for the InVeil port (see ../../PORTING_NOTES.md).
 * Names the source's ASSUME, the port's added assumptions, and the facts that
 * the Veil model's sorts give for free, for the TLAPS side of the SMT
 * comparison in ../../smt.toml. It adds nothing about reachable states.
 *)
EXTENDS TendermintAcc_004_draft, FiniteSets, Integers

\* The source's ASSUME, named.
ASSUME SourceN == N = Cardinality(Corr \union Faulty)

\* Not in the source: the Veil model's assumptions [N_3T1], [Faulty_lt_quorum]
\* (~FaultyQuorum, fewer than 2T + 1 faulty processes), [Corr_Faulty_disjoint]
\* and [MaxRound_nonneg].
ASSUME Added ==
  /\ N = 3 * T + 1
  /\ Cardinality(Faulty) < 2 * T + 1
  /\ Corr \cap Faulty = {}
  /\ MaxRound >= 0

\* Sorts of the Veil constants: N, T, MaxRound : Int, finite process sets, the
\* proposer function on Rounds, and NilValue outside Values ([NilValue_not_value]).
ASSUME ConstantSorts ==
  /\ N \in Int /\ T \in Int /\ MaxRound \in Int
  /\ IsFiniteSet(Corr) /\ IsFiniteSet(Faulty)
  /\ Proposer \in [Rounds -> AllProcs]
  /\ NilValue \notin Values

\* Sorts of the Veil state: functions on Corr (rounds as Int), the messages of
\* msgsPropose[r], msgsPrevote[r] and msgsPrecommit[r] stored by their payload,
\* with the record's round field equal to r, and evidence sets of such
\* records with rounds in RoundsOrNil.
ProposeMsgs(R) ==
  [type: {"PROPOSAL"}, src: AllProcs, round: R, proposal: ValuesOrNil, validRound: RoundsOrNil]
PreMsgs(t, R) == [type: {t}, src: AllProcs, round: R, id: ValuesOrNil]

StateSorts ==
  /\ round \in [Corr -> Int]
  /\ step \in [Corr -> {"PROPOSE", "PREVOTE", "PRECOMMIT", "DECIDED"}]
  /\ decision \in [Corr -> ValuesOrNil]
  /\ lockedValue \in [Corr -> ValuesOrNil]
  /\ lockedRound \in [Corr -> Int]
  /\ validValue \in [Corr -> ValuesOrNil]
  /\ validRound \in [Corr -> Int]
  /\ msgsPropose \in [Rounds -> SUBSET ProposeMsgs(Rounds)]
  /\ \A r \in Rounds: \A m \in msgsPropose[r]: m.round = r
  /\ msgsPrevote \in [Rounds -> SUBSET PreMsgs("PREVOTE", Rounds)]
  /\ \A r \in Rounds: \A m \in msgsPrevote[r]: m.round = r
  /\ msgsPrecommit \in [Rounds -> SUBSET PreMsgs("PRECOMMIT", Rounds)]
  /\ \A r \in Rounds: \A m \in msgsPrecommit[r]: m.round = r
  /\ evidencePropose \subseteq ProposeMsgs(RoundsOrNil)
  /\ evidencePrevote \subseteq PreMsgs("PREVOTE", RoundsOrNil)
  /\ evidencePrecommit \subseteq PreMsgs("PRECOMMIT", RoundsOrNil)
  /\ action \in {"Init", "InsertProposal", "UponProposalInPropose",
                 "UponProposalInProposeAndPrevote", "UponQuorumOfPrevotesAny",
                 "UponProposalInPrevoteOrCommitAndPrevote", "UponQuorumOfPrecommitsAny",
                 "UponProposalInPrecommitNoDecision", "OnTimeoutPropose",
                 "OnQuorumOfNilPrevotes", "OnRoundCatchup"}
===============================================================================
