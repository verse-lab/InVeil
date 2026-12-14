---- MODULE Voting_proof ----
EXTENDS Voting_proofDefs

\* BEGIN AGENT HELPERS
\* END AGENT HELPERS

THEOREM AllSafeAtZero_T == \A v \in Value : SafeAt(0, v)
\* BEGIN AGENT PROOF tlaplus_examples_PaxosHowToWinATuringAward/Voting_proof_AllSafeAtZero_T.tla
BY SMTT("r10") DEF SafeAt
\* END AGENT PROOF tlaplus_examples_PaxosHowToWinATuringAward/Voting_proof_AllSafeAtZero_T.tla

THEOREM ChoosableThm_T ==
    \A b \in Ballot, v \in Value : ChosenAt(b, v) => NoneOtherChoosableAt(b, v)
\* BEGIN AGENT PROOF tlaplus_examples_PaxosHowToWinATuringAward/Voting_proof_ChoosableThm_T.tla
BY SMTT("r10") DEF ChosenAt, NoneOtherChoosableAt
\* END AGENT PROOF tlaplus_examples_PaxosHowToWinATuringAward/Voting_proof_ChoosableThm_T.tla

THEOREM ShowsSafety_T ==
    Inv => \A Q \in Quorum, b \in Ballot, v \in Value :
              ShowsSafeAt(Q, b, v) => SafeAt(b, v)
\* BEGIN AGENT PROOF tlaplus_examples_PaxosHowToWinATuringAward/Voting_proof_ShowsSafety_T.tla
<1>1. SUFFICES ASSUME Inv,
                      NEW Q \in Quorum, NEW b \in Ballot, NEW v \in Value,
                      ShowsSafeAt(Q, b, v)
               PROVE  SafeAt(b, v)
  BY SMTT("r10")
<1>2. Q \subseteq Acceptor
  BY <1>1, QuorumAssumption, SMTT("r10")
<1>3. \A a \in Q : maxBal[a] \in Int /\ maxBal[a] >= b
  BY <1>1, <1>2, SMTT("r10") DEF Inv, TypeOK, ShowsSafeAt, Ballot
<1>4. PICK c \in -1..(b-1) :
          /\ (c /= -1) => \E a \in Q : VotedFor(a, c, v)
          /\ \A d \in (c+1)..(b-1), a \in Q : DidNotVoteAt(a, d)
  BY <1>1, SMTT("r10") DEF ShowsSafeAt
<1>5. SUFFICES ASSUME NEW d \in 0..(b-1)
               PROVE  NoneOtherChoosableAt(d, v)
  BY SMTT("r10") DEF SafeAt
<1>6. CASE d < c
  <2>1. c /= -1 /\ c \in Ballot
    BY <1>1, <1>4, <1>6, SMTT("r10") DEF Ballot
  <2>2. PICK a0 \in Q : VotedFor(a0, c, v)
    BY <1>4, <2>1, SMTT("r10")
  <2>3. SafeAt(c, v)
    BY <1>1, <1>2, <2>1, <2>2, SMTT("r10") DEF Inv, VotesSafe
  <2>4. d \in 0..(c-1)
    BY <1>1, <1>4, <1>6, SMTT("r10") DEF Ballot
  <2>5. QED
    BY <2>3, <2>4, SMTT("r10") DEF SafeAt
<1>7. CASE d = c
  <2>1. c /= -1 /\ c \in Ballot
    BY <1>1, <1>4, <1>7, SMTT("r10") DEF Ballot
  <2>2. PICK a0 \in Q : VotedFor(a0, c, v)
    BY <1>4, <2>1, SMTT("r10")
  <2>3. \A a \in Q : VotedFor(a, c, v) \/ CannotVoteAt(a, c)
    <3>1. SUFFICES ASSUME NEW a \in Q, ~VotedFor(a, c, v)
                   PROVE  CannotVoteAt(a, c)
      BY SMTT("r10")
    <3>2. maxBal[a] > c
      BY <1>1, <1>3, <1>4, SMTT("r10") DEF Ballot
    <3>3. DidNotVoteAt(a, c)
      <4>1. SUFFICES ASSUME NEW w \in Value, VotedFor(a, c, w)
                     PROVE  FALSE
        BY SMTT("r10") DEF DidNotVoteAt
      <4>2. w = v
        BY <1>1, <1>2, <2>1, <2>2, <4>1, SMTT("r10") DEF Inv, OneValuePerBallot
      <4>3. QED
        BY <3>1, <4>1, <4>2, SMTT("r10")
    <3>4. QED
      BY <3>2, <3>3, SMTT("r10") DEF CannotVoteAt
  <2>4. QED
    BY <1>1, <2>3, <1>7, SMTT("r10") DEF NoneOtherChoosableAt
<1>8. CASE d > c
  <2>1. d \in (c+1)..(b-1)
    BY <1>1, <1>4, <1>8, SMTT("r10") DEF Ballot
  <2>2. \A a \in Q : CannotVoteAt(a, d)
    <3>1. SUFFICES ASSUME NEW a \in Q
                   PROVE  CannotVoteAt(a, d)
      BY SMTT("r10")
    <3>2. maxBal[a] > d
      BY <1>1, <1>3, <2>1, SMTT("r10") DEF Ballot
    <3>3. DidNotVoteAt(a, d)
      BY <1>4, <2>1, SMTT("r10")
    <3>4. QED
      BY <3>2, <3>3, SMTT("r10") DEF CannotVoteAt
  <2>3. QED
    BY <1>1, <2>2, SMTT("r10") DEF NoneOtherChoosableAt
<1>9. QED
  BY <1>1, <1>4, <1>6, <1>7, <1>8, SMTT("r10") DEF Ballot
\* END AGENT PROOF tlaplus_examples_PaxosHowToWinATuringAward/Voting_proof_ShowsSafety_T.tla
====
