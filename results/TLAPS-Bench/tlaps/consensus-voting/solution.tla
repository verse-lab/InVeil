---- MODULE Voting ----
EXTENDS VotingDefs

\* BEGIN AGENT HELPERS
LEMMA VH_QuorumNonEmpty == \A Q \in Quorum : Q # {}
  BY QuorumAssumption, SMTT("r30")

LEMMA VH_QuorumSub == \A Q \in Quorum : Q \subseteq Acceptor
  BY QuorumAssumption, SMTT("r30")

LEMMA VH_QuorumInter ==
  \A Q1, Q2 \in Quorum : \E a \in Acceptor : a \in Q1 /\ a \in Q2
  BY QuorumAssumption, SMTT("r30")

LEMMA VH_InitInv == Init => Inv
<1> SUFFICES ASSUME Init PROVE Inv
  BY SMTT("r30")
<1>1. TypeOK
  BY SMTT("r30") DEF Init, TypeOK, Ballot
<1>2. VotesSafe
  BY SMTT("r30") DEF Init, VotesSafe, VotedFor
<1>3. OneValuePerBallot
  BY SMTT("r30") DEF Init, OneValuePerBallot, VotedFor
<1>4. QED
  BY <1>1, <1>2, <1>3, SMTT("r30") DEF Inv

LEMMA VH_StepFacts ==
  ASSUME TypeOK, [Next]_<<votes, maxBal>>
  PROVE  /\ TypeOK'
         /\ \A a \in Acceptor : votes[a] \subseteq votes'[a]
         /\ \A a \in Acceptor : maxBal'[a] >= maxBal[a]
         /\ \A a \in Acceptor, c \in Ballot :
               (maxBal[a] > c /\ DidNotVoteAt(a, c)) => DidNotVoteAt(a, c)'
<1>1. CASE UNCHANGED <<votes, maxBal>>
  <2>1. votes' = votes /\ maxBal' = maxBal
    BY <1>1, SMTT("r30")
  <2>2. QED
    BY <2>1, SMTT("r30") DEF TypeOK, DidNotVoteAt, VotedFor, Ballot
<1>2. CASE Next
  <2>1. PICK a0 \in Acceptor, b0 \in Ballot :
          \/ IncreaseMaxBal(a0, b0)
          \/ \E v0 \in Value : VoteFor(a0, b0, v0)
    BY <1>2, SMTT("r30") DEF Next
  <2>2. CASE IncreaseMaxBal(a0, b0)
    <3>1. /\ votes' = votes
          /\ maxBal' = [maxBal EXCEPT ![a0] = b0]
          /\ b0 > maxBal[a0]
      BY <2>2, SMTT("r30") DEF IncreaseMaxBal
    <3>2. QED
      BY <3>1, SMTT("r30") DEF TypeOK, DidNotVoteAt, VotedFor, Ballot
  <2>3. CASE \E v0 \in Value : VoteFor(a0, b0, v0)
    <3>1. PICK v0 \in Value : VoteFor(a0, b0, v0)
      BY <2>3, SMTT("r30")
    <3>2. /\ votes' = [votes EXCEPT ![a0] = votes[a0] \cup {<<b0, v0>>}]
          /\ maxBal' = [maxBal EXCEPT ![a0] = b0]
          /\ maxBal[a0] <= b0
      BY <3>1, SMTT("r30") DEF VoteFor
    <3>3. TypeOK'
      BY <3>2, SMTT("r30") DEF TypeOK, Ballot
    <3>4. \A a \in Acceptor : votes[a] \subseteq votes'[a]
      BY <3>2, SMTT("r30") DEF TypeOK
    <3>5. \A a \in Acceptor : maxBal'[a] >= maxBal[a]
      BY <3>2, SMTT("r30") DEF TypeOK, Ballot
    <3>6. ASSUME NEW a \in Acceptor, NEW c \in Ballot,
                 maxBal[a] > c, DidNotVoteAt(a, c)
          PROVE  DidNotVoteAt(a, c)'
      <4>1. CASE a = a0
        <5>1. b0 # c
          BY <3>2, <3>6, <4>1, SMTT("r30") DEF TypeOK, Ballot
        <5>2. votes'[a] = votes[a] \cup {<<b0, v0>>}
          BY <3>2, <4>1, SMTT("r30") DEF TypeOK
        <5>3. QED
          BY <5>1, <5>2, <3>6, SMTT("r30") DEF DidNotVoteAt, VotedFor
      <4>2. CASE a # a0
        <5>1. votes'[a] = votes[a]
          BY <3>2, <4>2, SMTT("r30") DEF TypeOK
        <5>2. QED
          BY <5>1, <3>6, SMTT("r30") DEF DidNotVoteAt, VotedFor
      <4>3. QED
        BY <4>1, <4>2, SMTT("r30")
    <3>7. QED
      BY <3>3, <3>4, <3>5, <3>6, SMTT("r30")
  <2>4. QED
    BY <2>1, <2>2, <2>3, SMTT("r30")
<1>3. QED
  BY <1>1, <1>2, SMTT("r30")

LEMMA VH_ShowsSafety ==
  ASSUME Inv, NEW Q \in Quorum, NEW b \in Ballot, NEW v \in Value,
         ShowsSafeAt(Q, b, v)
  PROVE  SafeAt(b, v)
<1>0. /\ TypeOK
      /\ VotesSafe
      /\ OneValuePerBallot
      /\ Q \subseteq Acceptor
  BY QuorumAssumption, SMTT("r30") DEF Inv
<1>1. \A a \in Q : maxBal[a] \geq b
  BY SMTT("r30") DEF ShowsSafeAt
<1>2. PICK c \in -1..(b-1) :
        /\ (c # -1) => \E a \in Q : VotedFor(a, c, v)
        /\ \A d \in (c+1)..(b-1), a \in Q : DidNotVoteAt(a, d)
  BY SMTT("r30") DEF ShowsSafeAt
<1>3. \A a \in Q : maxBal[a] \in Int
  BY <1>0, SMTT("r30") DEF TypeOK, Ballot
<1> SUFFICES ASSUME NEW d \in 0..(b-1) PROVE NoneOtherChoosableAt(d, v)
  BY SMTT("r30") DEF SafeAt
<1>4. CASE c < d
  <2>1. ASSUME NEW a \in Q PROVE CannotVoteAt(a, d)
    <3>1. maxBal[a] > d
      BY <1>1, <1>3, SMTT("r30") DEF Ballot
    <3>2. d \in (c+1)..(b-1)
      BY <1>4, SMTT("r30") DEF Ballot
    <3>3. DidNotVoteAt(a, d)
      BY <1>2, <3>2, SMTT("r30")
    <3>4. QED
      BY <3>1, <3>3, SMTT("r30") DEF CannotVoteAt
  <2>2. QED
    BY <2>1, SMTT("r30") DEF NoneOtherChoosableAt
<1>5. CASE c = d
  <2>0. c # -1
    BY <1>5, SMTT("r30") DEF Ballot
  <2>1. PICK a0 \in Q : VotedFor(a0, d, v)
    BY <1>2, <1>5, <2>0, SMTT("r30")
  <2>2. d \in Ballot
    BY SMTT("r30") DEF Ballot
  <2>3. ASSUME NEW a \in Q PROVE VotedFor(a, d, v) \/ CannotVoteAt(a, d)
    <3>1. CASE VotedFor(a, d, v)
      BY <3>1, SMTT("r30")
    <3>2. CASE ~VotedFor(a, d, v)
      <4>1. maxBal[a] > d
        BY <1>1, <1>3, SMTT("r30") DEF Ballot
      <4>2. DidNotVoteAt(a, d)
        <5> SUFFICES ASSUME NEW w \in Value, VotedFor(a, d, w) PROVE FALSE
          BY SMTT("r30") DEF DidNotVoteAt
        <5>1. w = v
          BY <2>1, <2>2, <1>0, SMTT("r30") DEF OneValuePerBallot
        <5>2. QED
          BY <5>1, <3>2, SMTT("r30")
      <4>3. QED
        BY <4>1, <4>2, SMTT("r30") DEF CannotVoteAt
    <3>3. QED
      BY <3>1, <3>2, SMTT("r30")
  <2>4. QED
    BY <2>3, SMTT("r30") DEF NoneOtherChoosableAt
<1>6. CASE d < c
  <2>0. c # -1
    BY <1>6, SMTT("r30") DEF Ballot
  <2>1. PICK a0 \in Q : VotedFor(a0, c, v)
    BY <1>2, <2>0, SMTT("r30")
  <2>2. c \in Ballot
    BY <1>6, SMTT("r30") DEF Ballot
  <2>3. SafeAt(c, v)
    BY <2>1, <2>2, <1>0, SMTT("r30") DEF VotesSafe
  <2>4. d \in 0..(c-1)
    BY <1>6, SMTT("r30") DEF Ballot
  <2>5. QED
    BY <2>3, <2>4, SMTT("r30") DEF SafeAt
<1>7. QED
  BY <1>4, <1>5, <1>6, SMTT("r30") DEF Ballot

LEMMA VH_SafeAtStable ==
  ASSUME TypeOK, [Next]_<<votes, maxBal>>,
         NEW b \in Ballot, NEW v \in Value, SafeAt(b, v)
  PROVE  SafeAt(b, v)'
<1>0. /\ TypeOK'
      /\ \A a \in Acceptor : votes[a] \subseteq votes'[a]
      /\ \A a \in Acceptor : maxBal'[a] >= maxBal[a]
      /\ \A a \in Acceptor, c \in Ballot :
            (maxBal[a] > c /\ DidNotVoteAt(a, c)) => DidNotVoteAt(a, c)'
  BY VH_StepFacts, SMTT("r30")
<1> SUFFICES ASSUME NEW c \in 0..(b-1) PROVE NoneOtherChoosableAt(c, v)'
  BY SMTT("r30") DEF SafeAt
<1>1. PICK Q \in Quorum : \A a \in Q : VotedFor(a, c, v) \/ CannotVoteAt(a, c)
  BY SMTT("r30") DEF SafeAt, NoneOtherChoosableAt
<1>2. Q \subseteq Acceptor
  BY QuorumAssumption, SMTT("r30")
<1>3. ASSUME NEW a \in Q PROVE VotedFor(a, c, v)' \/ CannotVoteAt(a, c)'
  <2>0. a \in Acceptor
    BY <1>2, SMTT("r30")
  <2>1. c \in Ballot
    BY SMTT("r30") DEF Ballot
  <2>2. CASE VotedFor(a, c, v)
    BY <2>2, <1>0, <2>0, SMTT("r30") DEF VotedFor
  <2>3. CASE CannotVoteAt(a, c)
    <3>1. maxBal[a] > c /\ DidNotVoteAt(a, c)
      BY <2>3, SMTT("r30") DEF CannotVoteAt
    <3>2. DidNotVoteAt(a, c)'
      BY <3>1, <1>0, <2>0, <2>1, SMTT("r30")
    <3>3. maxBal[a] \in Int /\ maxBal'[a] \in Int
      BY <1>0, <2>0, SMTT("r30") DEF TypeOK, Ballot
    <3>4. maxBal'[a] > c
      BY <3>1, <3>3, <1>0, <2>0, SMTT("r30")
    <3>5. QED
      BY <3>2, <3>4, SMTT("r30") DEF CannotVoteAt
  <2>4. QED
    BY <1>1, <2>2, <2>3, SMTT("r30")
<1>4. QED
  BY <1>3, SMTT("r30") DEF NoneOtherChoosableAt

LEMMA VH_NextInv == Inv /\ [Next]_<<votes, maxBal>> => Inv'
<1> SUFFICES ASSUME Inv, [Next]_<<votes, maxBal>> PROVE Inv'
  BY SMTT("r30")
<1>0. /\ TypeOK
      /\ VotesSafe
      /\ OneValuePerBallot
  BY SMTT("r30") DEF Inv
<1>1. TypeOK'
  BY <1>0, VH_StepFacts, SMTT("r30")
<1>2. /\ OneValuePerBallot'
      /\ \A a \in Acceptor, b \in Ballot, v \in Value :
            VotedFor(a, b, v)' => SafeAt(b, v)
  <2>1. CASE UNCHANGED <<votes, maxBal>>
    <3>1. votes' = votes
      BY <2>1, SMTT("r30")
    <3>2. \A a \in Acceptor, b \in Ballot, v \in Value :
             VotedFor(a, b, v)' <=> VotedFor(a, b, v)
      BY <3>1, SMTT("r30") DEF VotedFor
    <3>3. QED
      BY <3>2, <1>0, SMTT("r30") DEF OneValuePerBallot, VotesSafe
  <2>2. CASE Next
    <3>1. PICK a0 \in Acceptor, b0 \in Ballot :
            \/ IncreaseMaxBal(a0, b0)
            \/ \E v0 \in Value : VoteFor(a0, b0, v0)
      BY <2>2, SMTT("r30") DEF Next
    <3>2. CASE IncreaseMaxBal(a0, b0)
      <4>1. votes' = votes
        BY <3>2, SMTT("r30") DEF IncreaseMaxBal
      <4>2. \A a \in Acceptor, b \in Ballot, v \in Value :
               VotedFor(a, b, v)' <=> VotedFor(a, b, v)
        BY <4>1, SMTT("r30") DEF VotedFor
      <4>3. QED
        BY <4>2, <1>0, SMTT("r30") DEF OneValuePerBallot, VotesSafe
    <3>3. CASE \E v0 \in Value : VoteFor(a0, b0, v0)
      <4>1. PICK v0 \in Value : VoteFor(a0, b0, v0)
        BY <3>3, SMTT("r30")
      <4>2. \A a \in Acceptor, b \in Ballot, v \in Value :
               VotedFor(a, b, v)' <=> (VotedFor(a, b, v) \/ (a = a0 /\ b = b0 /\ v = v0))
        BY <4>1, <1>0, SMTT("r30") DEF VoteFor, VotedFor, TypeOK
      <4>3. ASSUME NEW x \in Acceptor, NEW w \in Value, VotedFor(x, b0, w)
            PROVE  w = v0
        <5>1. CASE x = a0
          BY <5>1, <4>3, <4>1, SMTT("r30") DEF VoteFor, VotedFor
        <5>2. CASE x # a0
          BY <5>2, <4>3, <4>1, SMTT("r30") DEF VoteFor, VotedFor
        <5>3. QED
          BY <5>1, <5>2, SMTT("r30")
      <4>4. OneValuePerBallot'
        <5> SUFFICES ASSUME NEW a1 \in Acceptor, NEW a2 \in Acceptor, NEW b \in Ballot,
                            NEW v1 \in Value, NEW v2 \in Value,
                            VotedFor(a1, b, v1)', VotedFor(a2, b, v2)'
                     PROVE  v1 = v2
          BY SMTT("r30") DEF OneValuePerBallot
        <5>1. CASE VotedFor(a1, b, v1) /\ VotedFor(a2, b, v2)
          BY <5>1, <1>0, SMTT("r30") DEF OneValuePerBallot
        <5>2. CASE a1 = a0 /\ b = b0 /\ v1 = v0 /\ a2 = a0 /\ b = b0 /\ v2 = v0
          BY <5>2, SMTT("r30")
        <5>3. CASE a1 = a0 /\ b = b0 /\ v1 = v0 /\ VotedFor(a2, b, v2)
          BY <5>3, <4>3, SMTT("r30")
        <5>4. CASE VotedFor(a1, b, v1) /\ a2 = a0 /\ b = b0 /\ v2 = v0
          BY <5>4, <4>3, SMTT("r30")
        <5>5. QED
          BY <4>2, <5>1, <5>2, <5>3, <5>4, SMTT("r30")
      <4>5. \A a \in Acceptor, b \in Ballot, v \in Value :
               VotedFor(a, b, v)' => SafeAt(b, v)
        <5> SUFFICES ASSUME NEW a \in Acceptor, NEW b \in Ballot, NEW v \in Value,
                            VotedFor(a, b, v)'
                     PROVE  SafeAt(b, v)
          BY SMTT("r30")
        <5>1. CASE VotedFor(a, b, v)
          BY <5>1, <1>0, SMTT("r30") DEF VotesSafe
        <5>2. CASE a = a0 /\ b = b0 /\ v = v0
          <6>1. PICK Q \in Quorum : ShowsSafeAt(Q, b0, v0)
            BY <4>1, SMTT("r30") DEF VoteFor
          <6>2. SafeAt(b0, v0)
            BY <6>1, VH_ShowsSafety, SMTT("r30")
          <6>3. QED
            BY <6>2, <5>2, SMTT("r30")
        <5>3. QED
          BY <4>2, <5>1, <5>2, SMTT("r30")
      <4>6. QED
        BY <4>4, <4>5, SMTT("r30")
    <3>4. QED
      BY <3>1, <3>2, <3>3, SMTT("r30")
  <2>3. QED
    BY <2>1, <2>2, SMTT("r30")
<1>3. VotesSafe'
  <2> SUFFICES ASSUME NEW a \in Acceptor, NEW b \in Ballot, NEW v \in Value,
                      VotedFor(a, b, v)'
               PROVE  SafeAt(b, v)'
    BY SMTT("r30") DEF VotesSafe
  <2>1. SafeAt(b, v)
    BY <1>2, SMTT("r30")
  <2>2. QED
    BY <2>1, <1>0, VH_SafeAtStable, SMTT("r30")
<1>4. QED
  BY <1>1, <1>2, <1>3, SMTT("r30") DEF Inv

LEMMA VH_InvConsistency == Inv => Consistency
<1> SUFFICES ASSUME Inv PROVE Consistency
  BY SMTT("r30")
<1>0. /\ TypeOK
      /\ VotesSafe
      /\ OneValuePerBallot
  BY SMTT("r30") DEF Inv
<1>1. ASSUME NEW b1 \in Ballot, NEW b2 \in Ballot, NEW v1 \in Value, NEW v2 \in Value,
             b1 <= b2, ChosenAt(b1, v1), ChosenAt(b2, v2)
      PROVE  v1 = v2
  <2>1. PICK Q1 \in Quorum : \A a \in Q1 : VotedFor(a, b1, v1)
    BY <1>1, SMTT("r30") DEF ChosenAt
  <2>2. PICK Q2 \in Quorum : \A a \in Q2 : VotedFor(a, b2, v2)
    BY <1>1, SMTT("r30") DEF ChosenAt
  <2>3. CASE b1 = b2
    <3>1. PICK a \in Acceptor : a \in Q1 /\ a \in Q2
      BY VH_QuorumInter, SMTT("r30")
    <3>2. VotedFor(a, b1, v1) /\ VotedFor(a, b1, v2)
      BY <2>1, <2>2, <2>3, <3>1, SMTT("r30")
    <3>3. QED
      BY <3>2, <1>0, SMTT("r30") DEF OneValuePerBallot
  <2>4. CASE b1 < b2
    <3>1. PICK a2 \in Q2 : TRUE
      BY VH_QuorumNonEmpty, SMTT("r30")
    <3>2. a2 \in Acceptor
      BY VH_QuorumSub, SMTT("r30")
    <3>3. SafeAt(b2, v2)
      BY <2>2, <3>1, <3>2, <1>0, SMTT("r30") DEF VotesSafe
    <3>4. b1 \in 0..(b2-1)
      BY <2>4, SMTT("r30") DEF Ballot
    <3>5. NoneOtherChoosableAt(b1, v2)
      BY <3>3, <3>4, SMTT("r30") DEF SafeAt
    <3>6. PICK Q \in Quorum : \A a \in Q : VotedFor(a, b1, v2) \/ CannotVoteAt(a, b1)
      BY <3>5, SMTT("r30") DEF NoneOtherChoosableAt
    <3>7. PICK a \in Acceptor : a \in Q /\ a \in Q1
      BY VH_QuorumInter, SMTT("r30")
    <3>8. VotedFor(a, b1, v1)
      BY <2>1, <3>7, SMTT("r30")
    <3>9. VotedFor(a, b1, v2)
      BY <3>6, <3>7, <3>8, SMTT("r30") DEF CannotVoteAt, DidNotVoteAt
    <3>10. QED
      BY <3>8, <3>9, <1>0, SMTT("r30") DEF OneValuePerBallot
  <2>5. QED
    BY <2>3, <2>4, <1>1, SMTT("r30") DEF Ballot
<1>2. ASSUME NEW v1 \in chosen, NEW v2 \in chosen PROVE v1 = v2
  <2>1. PICK b1 \in Ballot : ChosenAt(b1, v1)
    BY SMTT("r30") DEF chosen
  <2>2. PICK b2 \in Ballot : ChosenAt(b2, v2)
    BY SMTT("r30") DEF chosen
  <2>3. v1 \in Value /\ v2 \in Value
    BY SMTT("r30") DEF chosen
  <2>4. CASE b1 <= b2
    BY <1>1, <2>1, <2>2, <2>3, <2>4, SMTT("r30")
  <2>5. CASE b2 <= b1
    BY <1>1, <2>1, <2>2, <2>3, <2>5, SMTT("r30")
  <2>6. QED
    BY <2>4, <2>5, SMTT("r30") DEF Ballot
<1>3. CASE chosen = {}
  BY <1>3, SMTT("r30") DEF Consistency
<1>4. CASE chosen # {}
  <2>1. PICK v \in chosen : TRUE
    BY <1>4, SMTT("r30")
  <2>2. v \in Value
    BY <2>1, SMTT("r30") DEF chosen
  <2>3. chosen = {v}
    BY <1>2, <2>1, SMTT("r30")
  <2>4. QED
    BY <2>2, <2>3, SMTT("r30") DEF Consistency
<1>5. QED
  BY <1>3, <1>4, SMTT("r30")
\* END AGENT HELPERS

THEOREM Invariant == Spec => []Inv
\* BEGIN AGENT PROOF Consensus/Voting_Invariant.tla
<1>1. Init => Inv
  BY VH_InitInv, SMTT("r30")
<1>2. Inv /\ [Next]_<<votes, maxBal>> => Inv'
  BY VH_NextInv, SMTT("r30")
<1>3. QED
  BY <1>1, <1>2, PTL DEF Spec
\* END AGENT PROOF Consensus/Voting_Invariant.tla

THEOREM Consistent == Spec => []Consistency
\* BEGIN AGENT PROOF Consensus/Voting_Consistent.tla
<1>1. Inv => Consistency
  BY VH_InvConsistency, SMTT("r30")
<1>2. QED
  BY <1>1, Invariant, PTL
\* END AGENT PROOF Consensus/Voting_Consistent.tla

THEOREM Refinement == Spec => C!Spec
\* BEGIN AGENT PROOF Consensus/Voting_Refinement.tla
<1>1. Init => C!Init
  <2> SUFFICES ASSUME Init PROVE chosen = {}
    BY SMTT("r30") DEF C!Init
  <2>1. ASSUME NEW v \in Value, NEW b \in Ballot, ChosenAt(b, v) PROVE FALSE
    <3>1. PICK Q \in Quorum : \A a \in Q : VotedFor(a, b, v)
      BY <2>1, SMTT("r30") DEF ChosenAt
    <3>2. PICK a \in Q : TRUE
      BY VH_QuorumNonEmpty, SMTT("r30")
    <3>3. a \in Acceptor
      BY <3>2, VH_QuorumSub, SMTT("r30")
    <3>4. QED
      BY <3>1, <3>2, <3>3, SMTT("r30") DEF Init, VotedFor
  <2>2. QED
    BY <2>1, SMTT("r30") DEF chosen
<1>2. Inv /\ Consistency' /\ [Next]_<<votes, maxBal>> => [C!Next]_chosen
  <2> SUFFICES ASSUME Inv, Consistency', [Next]_<<votes, maxBal>>
               PROVE  [C!Next]_chosen
    BY SMTT("r30")
  <2>1. CASE chosen' = chosen
    BY <2>1, SMTT("r30")
  <2>2. CASE chosen' # chosen
    <3>1. chosen \subseteq chosen'
      <4>1. \A a \in Acceptor : votes[a] \subseteq votes'[a]
        BY VH_StepFacts, SMTT("r30") DEF Inv
      <4>2. \A b \in Ballot, v \in Value : ChosenAt(b, v) => ChosenAt(b, v)'
        BY <4>1, VH_QuorumSub, SMTT("r30") DEF ChosenAt, VotedFor
      <4>3. QED
        BY <4>2, SMTT("r30") DEF chosen
    <3>2. PICK v \in Value : chosen' = {v}
      BY <3>1, <2>2, SMTT("r30") DEF Consistency
    <3>3. chosen = {}
      BY <3>1, <3>2, <2>2, SMTT("r30")
    <3>4. QED
      BY <3>2, <3>3, SMTT("r30") DEF C!Next
  <2>3. QED
    BY <2>1, <2>2, SMTT("r30")
<1>3. QED
  BY <1>1, <1>2, Invariant, Consistent, PTL DEF Spec, C!Spec
\* END AGENT PROOF Consensus/Voting_Refinement.tla
====
