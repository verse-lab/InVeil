---- MODULE Voting ----
EXTENDS VotingDefs

\* BEGIN AGENT HELPERS

ChosenUniqueVH == \A v, w \in chosen : v = w

LEMMA TypeOKStepVH ==
  ASSUME TypeOK, [Next]_<<votes, maxBal>>
  PROVE  TypeOK'
<1>1. CASE UNCHANGED <<votes, maxBal>>
  BY <1>1, SMTT("r30") DEF TypeOK
<1>2. ASSUME NEW a \in Acceptor, NEW b \in Ballot, IncreaseMaxBal(a, b)
      PROVE  TypeOK'
  BY <1>2, SMTT("r30") DEF TypeOK, IncreaseMaxBal
<1>3. ASSUME NEW a \in Acceptor, NEW b \in Ballot, NEW v \in Value,
             VoteFor(a, b, v)
      PROVE  TypeOK'
  BY <1>3, SMTT("r30") DEF TypeOK, VoteFor
<1>4. QED
  BY <1>1, <1>2, <1>3, SMTT("r30") DEF Next

LEMMA VotesGrowVH ==
  ASSUME TypeOK, [Next]_<<votes, maxBal>>
  PROVE  \A a \in Acceptor : votes[a] \subseteq votes'[a]
<1>1. CASE UNCHANGED <<votes, maxBal>>
  BY <1>1, SMTT("r30")
<1>2. ASSUME NEW a \in Acceptor, NEW b \in Ballot, IncreaseMaxBal(a, b)
      PROVE  \A x \in Acceptor : votes[x] \subseteq votes'[x]
  BY <1>2, SMTT("r30") DEF IncreaseMaxBal
<1>3. ASSUME NEW a \in Acceptor, NEW b \in Ballot, NEW v \in Value,
             VoteFor(a, b, v)
      PROVE  \A x \in Acceptor : votes[x] \subseteq votes'[x]
  BY <1>3, SMTT("r30") DEF TypeOK, VoteFor
<1>4. QED
  BY <1>1, <1>2, <1>3, SMTT("r30") DEF Next

LEMMA VotedForGrowVH ==
  ASSUME TypeOK, [Next]_<<votes, maxBal>>,
         NEW a \in Acceptor, NEW b \in Ballot, NEW v \in Value,
         VotedFor(a, b, v)
  PROVE  VotedFor(a, b, v)'
BY VotesGrowVH, SMTT("r30") DEF VotedFor

LEMMA CannotVoteStepVH ==
  ASSUME TypeOK, [Next]_<<votes, maxBal>>,
         NEW a \in Acceptor, NEW c \in Ballot,
         CannotVoteAt(a, c)
  PROVE  CannotVoteAt(a, c)'
<1>1. CASE UNCHANGED <<votes, maxBal>>
  BY <1>1, SMTT("r30") DEF CannotVoteAt, DidNotVoteAt, VotedFor
<1>2. ASSUME NEW a1 \in Acceptor, NEW b1 \in Ballot, IncreaseMaxBal(a1, b1)
      PROVE  CannotVoteAt(a, c)'
  <2>1. maxBal'[a] > c
    BY <1>2, SMTT("r30") DEF IncreaseMaxBal, CannotVoteAt, TypeOK, Ballot
  <2>2. DidNotVoteAt(a, c)'
    BY <1>2, SMTT("r30") DEF IncreaseMaxBal, CannotVoteAt, DidNotVoteAt, VotedFor
  <2>3. QED
    BY <2>1, <2>2, SMTT("r30") DEF CannotVoteAt
<1>3. ASSUME NEW a1 \in Acceptor, NEW b1 \in Ballot, NEW v1 \in Value,
             VoteFor(a1, b1, v1)
      PROVE  CannotVoteAt(a, c)'
  <2>1. CASE a1 = a
    <3>1. b1 > c
      BY <1>3, <2>1, SMTT("r30") DEF VoteFor, CannotVoteAt, TypeOK, Ballot
    <3>2. maxBal'[a] = b1
      BY <1>3, <2>1, SMTT("r30") DEF VoteFor, TypeOK
    <3>3. votes'[a] = votes[a] \cup {<<b1, v1>>}
      BY <1>3, <2>1, SMTT("r30") DEF VoteFor, TypeOK
    <3>4. DidNotVoteAt(a, c)'
      BY <3>1, <3>3, SMTT("r30") DEF CannotVoteAt, DidNotVoteAt, VotedFor
    <3>5. QED
      BY <3>1, <3>2, <3>4, SMTT("r30") DEF CannotVoteAt
  <2>2. CASE a1 # a
    <3>1. maxBal'[a] = maxBal[a] /\ votes'[a] = votes[a]
      BY <1>3, <2>2, SMTT("r30") DEF VoteFor, TypeOK
    <3>2. QED
      BY <3>1, SMTT("r30") DEF CannotVoteAt, DidNotVoteAt, VotedFor
  <2>3. QED
    BY <2>1, <2>2, SMTT("r30")
<1>4. QED
  BY <1>1, <1>2, <1>3, SMTT("r30") DEF Next

LEMMA NoneOtherChoosableStepVH ==
  ASSUME TypeOK, [Next]_<<votes, maxBal>>,
         NEW c \in Ballot, NEW v \in Value,
         NoneOtherChoosableAt(c, v)
  PROVE  NoneOtherChoosableAt(c, v)'
<1>1. PICK Q \in Quorum : \A a \in Q : VotedFor(a, c, v) \/ CannotVoteAt(a, c)
  BY SMTT("r30") DEF NoneOtherChoosableAt
<1>2. \A a \in Q : VotedFor(a, c, v)' \/ CannotVoteAt(a, c)'
  <2> SUFFICES ASSUME NEW a \in Q
               PROVE  VotedFor(a, c, v)' \/ CannotVoteAt(a, c)'
    BY SMTT("r30")
  <2>1. a \in Acceptor
    BY QuorumAssumption, SMTT("r30")
  <2>2. CASE VotedFor(a, c, v)
    BY <2>1, <2>2, VotedForGrowVH, SMTT("r30")
  <2>3. CASE CannotVoteAt(a, c)
    BY <2>1, <2>3, CannotVoteStepVH, SMTT("r30")
  <2>4. QED
    BY <1>1, <2>2, <2>3, SMTT("r30")
<1>3. QED
  BY <1>2, SMTT("r30") DEF NoneOtherChoosableAt

LEMMA SafeAtStepVH ==
  ASSUME TypeOK, [Next]_<<votes, maxBal>>,
         NEW b \in Ballot, NEW v \in Value,
         SafeAt(b, v)
  PROVE  SafeAt(b, v)'
<1> SUFFICES ASSUME NEW c \in 0..(b-1)
             PROVE  NoneOtherChoosableAt(c, v)'
  BY SMTT("r30") DEF SafeAt
<1>1. c \in Ballot
  BY SMTT("r30") DEF Ballot
<1>2. NoneOtherChoosableAt(c, v)
  BY SMTT("r30") DEF SafeAt
<1>3. QED
  BY <1>1, <1>2, NoneOtherChoosableStepVH, SMTT("r30")

LEMMA ShowsSafetyVH ==
  ASSUME Inv, NEW Q \in Quorum, NEW b \in Ballot, NEW v \in Value,
         ShowsSafeAt(Q, b, v)
  PROVE  SafeAt(b, v)
<1>1. PICK c \in -1..(b-1) :
        /\ (c /= -1) => \E a \in Q : VotedFor(a, c, v)
        /\ \A d \in (c+1)..(b-1), a \in Q : DidNotVoteAt(a, d)
  BY SMTT("r30") DEF ShowsSafeAt
<1>2. \A a \in Q : maxBal[a] >= b
  BY SMTT("r30") DEF ShowsSafeAt
<1>3. Q \subseteq Acceptor
  BY QuorumAssumption, SMTT("r30")
<1> SUFFICES ASSUME NEW d \in 0..(b-1)
             PROVE  NoneOtherChoosableAt(d, v)
  BY SMTT("r30") DEF SafeAt
<1>4. CASE d > c
  <2>1. \A a \in Q : CannotVoteAt(a, d)
    BY <1>1, <1>2, <1>3, <1>4, SMTT("r30") DEF CannotVoteAt, Inv, TypeOK, Ballot
  <2>2. QED
    BY <2>1, SMTT("r30") DEF NoneOtherChoosableAt
<1>5. CASE d = c
  <2>1. PICK a0 \in Q : VotedFor(a0, c, v)
    BY <1>1, <1>5, SMTT("r30")
  <2>2. ASSUME NEW a \in Q
        PROVE  VotedFor(a, d, v) \/ CannotVoteAt(a, d)
    <3>1. CASE DidNotVoteAt(a, d)
      BY <3>1, <1>2, <1>3, SMTT("r30") DEF CannotVoteAt, Inv, TypeOK, Ballot
    <3>2. CASE ~DidNotVoteAt(a, d)
      <4>1. PICK w \in Value : VotedFor(a, d, w)
        BY <3>2, SMTT("r30") DEF DidNotVoteAt
      <4>2. w = v
        BY <4>1, <2>1, <1>3, <1>5, SMTT("r30") DEF Inv, OneValuePerBallot, Ballot
      <4>3. QED
        BY <4>1, <4>2, SMTT("r30")
    <3>3. QED
      BY <3>1, <3>2, SMTT("r30")
  <2>3. QED
    BY <2>2, SMTT("r30") DEF NoneOtherChoosableAt
<1>6. CASE d < c
  <2>1. PICK a0 \in Q : VotedFor(a0, c, v)
    BY <1>1, <1>6, SMTT("r30")
  <2>2. c \in Ballot
    BY <1>6, SMTT("r30") DEF Ballot
  <2>3. SafeAt(c, v)
    BY <2>1, <2>2, <1>3, SMTT("r30") DEF Inv, VotesSafe
  <2>4. QED
    BY <2>3, <1>6, SMTT("r30") DEF SafeAt
<1>7. QED
  BY <1>4, <1>5, <1>6, SMTT("r30")

LEMMA ChosenOrderedVH ==
  ASSUME Inv, NEW b \in Ballot, NEW c \in Ballot, b =< c,
         NEW v \in Value, NEW w \in Value,
         ChosenAt(b, v), ChosenAt(c, w)
  PROVE  v = w
<1>1. PICK Qv \in Quorum : \A a \in Qv : VotedFor(a, b, v)
  BY SMTT("r30") DEF ChosenAt
<1>2. PICK Qw \in Quorum : \A a \in Qw : VotedFor(a, c, w)
  BY SMTT("r30") DEF ChosenAt
<1>3. CASE b = c
  <2>1. PICK a \in Qv \cap Qw : TRUE
    BY QuorumAssumption, SMTT("r30")
  <2>2. a \in Acceptor
    BY <2>1, QuorumAssumption, SMTT("r30")
  <2>3. QED
    BY <1>1, <1>2, <1>3, <2>1, <2>2, SMTT("r30") DEF Inv, OneValuePerBallot
<1>4. CASE b < c
  <2>1. PICK a0 \in Qw : TRUE
    BY QuorumAssumption, SMTT("r30")
  <2>2. a0 \in Acceptor
    BY <2>1, QuorumAssumption, SMTT("r30")
  <2>3. SafeAt(c, w)
    BY <1>2, <2>1, <2>2, SMTT("r30") DEF Inv, VotesSafe
  <2>4. NoneOtherChoosableAt(b, w)
    BY <2>3, <1>4, SMTT("r30") DEF SafeAt, Ballot
  <2>5. PICK Q \in Quorum : \A a \in Q : VotedFor(a, b, w) \/ CannotVoteAt(a, b)
    BY <2>4, SMTT("r30") DEF NoneOtherChoosableAt
  <2>6. PICK a \in Q \cap Qv : TRUE
    BY QuorumAssumption, SMTT("r30")
  <2>7. a \in Acceptor
    BY <2>6, QuorumAssumption, SMTT("r30")
  <2>8. VotedFor(a, b, v)
    BY <1>1, <2>6, SMTT("r30")
  <2>9. CASE VotedFor(a, b, w)
    BY <2>7, <2>8, <2>9, SMTT("r30") DEF Inv, OneValuePerBallot
  <2>10. CASE CannotVoteAt(a, b)
    BY <2>8, <2>10, SMTT("r30") DEF CannotVoteAt, DidNotVoteAt
  <2>11. QED
    BY <2>5, <2>6, <2>9, <2>10, SMTT("r30")
<1>5. QED
  BY <1>3, <1>4, SMTT("r30") DEF Ballot

LEMMA ChosenUniqueLemmaVH ==
  Inv => ChosenUniqueVH
<1> SUFFICES ASSUME Inv, NEW v \in chosen, NEW w \in chosen
             PROVE  v = w
  BY SMTT("r30") DEF ChosenUniqueVH
<1>1. v \in Value /\ w \in Value
  BY SMTT("r30") DEF chosen
<1>2. PICK b \in Ballot : ChosenAt(b, v)
  BY SMTT("r30") DEF chosen
<1>3. PICK c \in Ballot : ChosenAt(c, w)
  BY SMTT("r30") DEF chosen
<1>4. CASE b =< c
  BY <1>1, <1>2, <1>3, <1>4, ChosenOrderedVH, SMTT("r30")
<1>5. CASE c =< b
  BY <1>1, <1>2, <1>3, <1>5, ChosenOrderedVH, SMTT("r30")
<1>6. QED
  BY <1>4, <1>5, SMTT("r30") DEF Ballot

LEMMA InvStepVH ==
  ASSUME Inv, [Next]_<<votes, maxBal>>
  PROVE  Inv'
<1>1. TypeOK'
  BY TypeOKStepVH, SMTT("r30") DEF Inv
<1>2. OneValuePerBallot'
  <2> SUFFICES ASSUME NEW a1 \in Acceptor, NEW a2 \in Acceptor, NEW b \in Ballot,
                      NEW v1 \in Value, NEW v2 \in Value,
                      VotedFor(a1, b, v1)', VotedFor(a2, b, v2)'
               PROVE  v1 = v2
    BY SMTT("r30") DEF OneValuePerBallot
  <2>1. CASE UNCHANGED <<votes, maxBal>>
    BY <2>1, SMTT("r30") DEF Inv, OneValuePerBallot, VotedFor
  <2>2. ASSUME NEW a \in Acceptor, NEW c \in Ballot, IncreaseMaxBal(a, c)
        PROVE  v1 = v2
    BY <2>2, SMTT("r30") DEF IncreaseMaxBal, Inv, OneValuePerBallot, VotedFor
  <2>3. ASSUME NEW a \in Acceptor, NEW c \in Ballot, NEW v \in Value,
               VoteFor(a, c, v)
        PROVE  v1 = v2
    <3>1. \A x \in Acceptor, d \in Ballot, u \in Value :
             VotedFor(x, d, u)' <=> (VotedFor(x, d, u) \/ (x = a /\ d = c /\ u = v))
      BY <2>3, SMTT("r30") DEF VoteFor, VotedFor, Inv, TypeOK
    <3>2. \A u \in Value : ~VotedFor(a, c, u)
      BY <2>3, SMTT("r30") DEF VoteFor, VotedFor
    <3>3. \A x \in Acceptor \ {a}, u \in Value : VotedFor(x, c, u) => u = v
      BY <2>3, SMTT("r30") DEF VoteFor, VotedFor
    <3>4. QED
      BY <3>1, <3>2, <3>3, SMTT("r30") DEF Inv, OneValuePerBallot
  <2>4. QED
    BY <2>1, <2>2, <2>3, SMTT("r30") DEF Next
<1>3. VotesSafe'
  <2> SUFFICES ASSUME NEW a1 \in Acceptor, NEW b \in Ballot, NEW v1 \in Value,
                      VotedFor(a1, b, v1)'
               PROVE  SafeAt(b, v1)'
    BY SMTT("r30") DEF VotesSafe
  <2>1. CASE VotedFor(a1, b, v1)
    BY <2>1, SafeAtStepVH, SMTT("r30") DEF Inv, VotesSafe
  <2>2. CASE ~VotedFor(a1, b, v1)
    <3>1. ASSUME NEW a \in Acceptor, NEW c \in Ballot, NEW v \in Value,
                 VoteFor(a, c, v)
          PROVE  SafeAt(b, v1)'
      <4>1. a = a1 /\ c = b /\ v = v1
        BY <2>2, <3>1, SMTT("r30") DEF VoteFor, VotedFor, Inv, TypeOK
      <4>2. PICK Q \in Quorum : ShowsSafeAt(Q, b, v1)
        BY <3>1, <4>1, SMTT("r30") DEF VoteFor
      <4>3. SafeAt(b, v1)
        BY <4>2, ShowsSafetyVH, SMTT("r30")
      <4>4. QED
        BY <4>3, SafeAtStepVH, SMTT("r30") DEF Inv
    <3>2. ASSUME NEW a \in Acceptor, NEW c \in Ballot, IncreaseMaxBal(a, c)
          PROVE  FALSE
      BY <2>2, <3>2, SMTT("r30") DEF IncreaseMaxBal, VotedFor
    <3>3. CASE UNCHANGED <<votes, maxBal>>
      BY <2>2, <3>3, SMTT("r30") DEF VotedFor
    <3>4. QED
      BY <3>1, <3>2, <3>3, SMTT("r30") DEF Next
  <2>3. QED
    BY <2>1, <2>2, SMTT("r30")
<1>4. QED
  BY <1>1, <1>2, <1>3, SMTT("r30") DEF Inv

\* END AGENT HELPERS

THEOREM  Invariance  ==  Spec => []Inv
\* BEGIN AGENT PROOF tlaplus_examples_PaxosHowToWinATuringAward/Voting_Invariance.tla
<1>1. Init => Inv
  BY SMTT("r30") DEF Init, Inv, TypeOK, VotesSafe, OneValuePerBallot, VotedFor
<1>2. Inv /\ [Next]_<<votes, maxBal>> => Inv'
  BY InvStepVH, SMTT("r30")
<1>3. QED
  BY <1>1, <1>2, PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_PaxosHowToWinATuringAward/Voting_Invariance.tla

THEOREM  Implementation  ==  Spec  => C!Spec
\* BEGIN AGENT PROOF tlaplus_examples_PaxosHowToWinATuringAward/Voting_Implementation.tla
<1>1. Init => C!Init
  <2> SUFFICES ASSUME Init PROVE chosen = {}
    BY SMTT("r30") DEF C!Init
  <2>1. ASSUME NEW v \in Value, NEW b \in Ballot PROVE ~ChosenAt(b, v)
    <3>1. SUFFICES ASSUME NEW Q \in Quorum PROVE \E a \in Q : ~VotedFor(a, b, v)
      BY SMTT("r30") DEF ChosenAt
    <3>2. PICK a \in Q : a \in Acceptor
      BY QuorumAssumption, SMTT("r30")
    <3>3. QED
      BY <3>2, SMTT("r30") DEF Init, VotedFor
  <2>2. QED
    BY <2>1, SMTT("r30") DEF chosen
<1>2. Inv => ChosenUniqueVH
  BY ChosenUniqueLemmaVH, SMTT("r30")
<1>3. Inv /\ ChosenUniqueVH' /\ [Next]_<<votes, maxBal>> => [C!Next]_chosen
  <2> SUFFICES ASSUME Inv, ChosenUniqueVH', [Next]_<<votes, maxBal>>
               PROVE  [C!Next]_chosen
    BY SMTT("r30")
  <2>1. chosen \subseteq chosen'
    <3>1. \A b \in Ballot, v \in Value : ChosenAt(b, v) => ChosenAt(b, v)'
      <4> SUFFICES ASSUME NEW b \in Ballot, NEW v \in Value, ChosenAt(b, v)
                   PROVE  ChosenAt(b, v)'
        BY SMTT("r30")
      <4>1. PICK Q \in Quorum : \A a \in Q : VotedFor(a, b, v)
        BY SMTT("r30") DEF ChosenAt
      <4>2. \A a \in Q : VotedFor(a, b, v)'
        BY <4>1, VotedForGrowVH, QuorumAssumption, SMTT("r30") DEF Inv
      <4>3. QED
        BY <4>2, SMTT("r30") DEF ChosenAt
    <3>2. QED
      BY <3>1, SMTT("r30") DEF chosen
  <2>2. chosen' \subseteq Value
    BY SMTT("r30") DEF chosen
  <2>3. CASE chosen' = chosen
    BY <2>3, SMTT("r30")
  <2>4. CASE chosen' # chosen
    <3>1. PICK v \in chosen' : TRUE
      BY <2>1, <2>4, SMTT("r30")
    <3>2. chosen' = {v}
      BY <3>1, SMTT("r30") DEF ChosenUniqueVH
    <3>3. chosen = {}
      BY <2>1, <2>4, <3>2, SMTT("r30")
    <3>4. QED
      BY <2>2, <3>1, <3>2, <3>3, SMTT("r30") DEF C!Next
  <2>5. QED
    BY <2>3, <2>4, SMTT("r30")
<1>4. QED
  BY <1>1, <1>2, <1>3, Invariance, PTL DEF Spec, C!Spec
\* END AGENT PROOF tlaplus_examples_PaxosHowToWinATuringAward/Voting_Implementation.tla
====
