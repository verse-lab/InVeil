---- MODULE Coverage ----
EXTENDS Integers

Corr == {0, 1, 2}
Faulty == {}
N == 3
T == 1
ValidValues == {0}
InvalidValues == {}
MaxRound == 2
Proposer == [r \in 0..MaxRound |-> IF r = 0 THEN 3 ELSE 0]

VARIABLES round, step, decision, locked_value, locked_round, valid_value, valid_round,
          msgs_propose, msgs_prevote, msgs_precommit, last_action

INSTANCE tendermint_single_indinv
====
