---- MODULE FaultCoverage ----
EXTENDS Integers, FiniteSets

Corr == {0, 1}
Faulty == {2}
N == 3
T == 1
ValidValues == {0}
InvalidValues == {}
MaxRound == 1
Proposer == [r \in 0..MaxRound |-> r]

VARIABLES round, step, decision, locked_value, locked_round, valid_value, valid_round,
          msgs_propose, msgs_prevote, msgs_precommit, last_action

INSTANCE tendermint_single_indinv

\* Diagnostic for the reachability of a quorum that includes faulty traffic.
NoFaultyPrevoteQuorum ==
  ~\E r \in 0..MaxRound, v \in ValidValues :
    LET votes == {m \in msgs_prevote[r] : m.id = v}
    IN /\ Cardinality(votes) >= 2 * T + 1
       /\ \E m \in votes : m.src \in Faulty
====
