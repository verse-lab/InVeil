---- MODULE Voting ----
EXTENDS VotingDefs

\* BEGIN AGENT HELPERS
VTypeOK == /\ votes \in [Acceptor -> SUBSET (Ballot \X Value)]
           /\ maxBal \in [Acceptor -> Ballot \cup {-1}]

VCannotVoteAt(a, b) == /\ maxBal[a] > b
                       /\ DidNotVoteAt(a, b)

VNoneOtherChoosableAt(b, v) ==
   \E Q \in Quorum :
     \A a \in Q : VotedFor(a, b, v) \/ VCannotVoteAt(a, b)

VSafeAt(b, v) == \A c \in 0..(b-1) : VNoneOtherChoosableAt(c, v)

VVotesSafe == \A a \in Acceptor, b \in Ballot, v \in Value :
                 VotedFor(a, b, v) => VSafeAt(b, v)

VOneValuePerBallot ==
    \A a1, a2 \in Acceptor, b \in Ballot, v1, v2 \in Value :
       VotedFor(a1, b, v1) /\ VotedFor(a2, b, v2) => (v1 = v2)

VInv == VTypeOK /\ VVotesSafe /\ VOneValuePerBallot

VChosenUnique == \A v, w \in chosen : v = w

LEMMA VQuorumFacts == \A Q \in Quorum : Q \subseteq Acceptor /\ Q # {}
<1> SUFFICES ASSUME NEW Q \in Quorum PROVE Q \subseteq Acceptor /\ Q # {}
  BY SMTT("r10")
<1>1. Q \subseteq Acceptor
  BY QuorumAssumption, SMTT("r10")
<1>2. Q \cap Q # {}
  BY QuorumAssumption, SMTT("r10")
<1> QED
  BY <1>1, <1>2, SMTT("r10")

LEMMA VStepFacts ==
  ASSUME VTypeOK, [Next]_<<votes, maxBal>>,
         NEW a \in Acceptor
  PROVE  /\ votes[a] \subseteq votes'[a]
         /\ maxBal'[a] \in Ballot \cup {-1}
         /\ maxBal'[a] >= maxBal[a]
         /\ \A vt \in votes'[a] \ votes[a] : vt[1] >= maxBal[a]
<1>1. CASE UNCHANGED <<votes, maxBal>>
  <2>1. votes' = votes /\ maxBal' = maxBal
    BY <1>1, SMTT("r10")
  <2>2. maxBal[a] \in Int
    BY SMTT("r10") DEF VTypeOK, Ballot
  <2> QED
    BY <2>1, <2>2, SMTT("r10") DEF VTypeOK
<1>2. CASE Next
  <2>1. PICK a0 \in Acceptor, b0 \in Ballot :
          \/ IncreaseMaxBal(a0, b0)
          \/ \E v0 \in Value : VoteFor(a0, b0, v0)
    BY <1>2, SMTT("r10") DEF Next
  <2>2. CASE IncreaseMaxBal(a0, b0)
    BY <2>2, SMTT("r10") DEF IncreaseMaxBal, VTypeOK, Ballot
  <2>3. CASE \E v0 \in Value : VoteFor(a0, b0, v0)
    <3>1. PICK v0 \in Value : VoteFor(a0, b0, v0)
      BY <2>3, SMTT("r10")
    <3> QED
      BY <3>1, SMTT("r10") DEF VoteFor, VTypeOK, Ballot
  <2> QED
    BY <2>1, <2>2, <2>3, SMTT("r10")
<1> QED
  BY <1>1, <1>2, SMTT("r10")

LEMMA VShowsSafety ==
  ASSUME VTypeOK, VVotesSafe, VOneValuePerBallot,
         NEW Q \in Quorum, NEW b \in Ballot, NEW v \in Value,
         ShowsSafeAt(Q, b, v)
  PROVE  VSafeAt(b, v)
<1>1. PICK c \in -1..(b-1) :
        /\ (c # -1) => \E a \in Q : VotedFor(a, c, v)
        /\ \A d \in (c+1)..(b-1), a \in Q : DidNotVoteAt(a, d)
  BY SMTT("r10") DEF ShowsSafeAt
<1>2. \A a \in Q : maxBal[a] \geq b
  BY SMTT("r10") DEF ShowsSafeAt
<1>3. Q \subseteq Acceptor
  BY VQuorumFacts, SMTT("r10")
<1>4. \A a \in Q : maxBal[a] \in Ballot \cup {-1}
  BY <1>3, SMTT("r10") DEF VTypeOK
<1>5. SUFFICES ASSUME NEW d \in 0..(b-1)
               PROVE  VNoneOtherChoosableAt(d, v)
  BY SMTT("r10") DEF VSafeAt
<1>6. CASE d \in (c+1)..(b-1)
  <2>1. \A a \in Q : VCannotVoteAt(a, d)
    <3> SUFFICES ASSUME NEW a \in Q PROVE VCannotVoteAt(a, d)
      BY SMTT("r10")
    <3>1. maxBal[a] > d
      BY <1>2, <1>4, SMTT("r10") DEF Ballot
    <3>2. DidNotVoteAt(a, d)
      BY <1>1, <1>6, SMTT("r10")
    <3> QED
      BY <3>1, <3>2, SMTT("r10") DEF VCannotVoteAt
  <2> QED
    BY <2>1, SMTT("r10") DEF VNoneOtherChoosableAt
<1>7. CASE d = c
  <2>1. c # -1
    BY <1>7, SMTT("r10") DEF Ballot
  <2>2. c \in Ballot
    BY <1>7, SMTT("r10") DEF Ballot
  <2>3. PICK a0 \in Q : VotedFor(a0, c, v)
    BY <1>1, <2>1, SMTT("r10")
  <2>4. \A a \in Q : VotedFor(a, c, v) \/ VCannotVoteAt(a, c)
    <3> SUFFICES ASSUME NEW a \in Q, ~VotedFor(a, c, v)
                 PROVE  VCannotVoteAt(a, c)
      BY SMTT("r10")
    <3>1. maxBal[a] > c
      BY <1>2, <1>4, <1>7, SMTT("r10") DEF Ballot
    <3>2. DidNotVoteAt(a, c)
      <4> SUFFICES ASSUME NEW w \in Value, VotedFor(a, c, w)
                   PROVE  FALSE
        BY SMTT("r10") DEF DidNotVoteAt
      <4>1. w = v
        BY <2>2, <2>3, <1>3, SMTT("r10") DEF VOneValuePerBallot
      <4> QED
        BY <4>1, SMTT("r10")
    <3> QED
      BY <3>1, <3>2, SMTT("r10") DEF VCannotVoteAt
  <2> QED
    BY <2>4, <1>7, SMTT("r10") DEF VNoneOtherChoosableAt
<1>8. CASE d < c
  <2>1. c # -1 /\ c \in Ballot
    BY <1>8, SMTT("r10") DEF Ballot
  <2>2. PICK a0 \in Q : VotedFor(a0, c, v)
    BY <1>1, <2>1, SMTT("r10")
  <2>3. VSafeAt(c, v)
    BY <2>1, <2>2, <1>3, SMTT("r10") DEF VVotesSafe
  <2>4. d \in 0..(c-1)
    BY <1>8, SMTT("r10") DEF Ballot
  <2> QED
    BY <2>3, <2>4, SMTT("r10") DEF VSafeAt
<1> QED
  BY <1>6, <1>7, <1>8, SMTT("r10") DEF Ballot

LEMMA VSafeAtStable ==
  ASSUME VTypeOK, [Next]_<<votes, maxBal>>,
         NEW b \in Ballot, NEW v \in Value, VSafeAt(b, v)
  PROVE  VSafeAt(b, v)'
<1> SUFFICES ASSUME NEW c \in 0..(b-1)
             PROVE  VNoneOtherChoosableAt(c, v)'
  BY SMTT("r10") DEF VSafeAt
<1>1. PICK Q \in Quorum : \A a \in Q : VotedFor(a, c, v) \/ VCannotVoteAt(a, c)
  BY SMTT("r10") DEF VSafeAt, VNoneOtherChoosableAt
<1>2. ASSUME NEW a \in Q
      PROVE  VotedFor(a, c, v)' \/ VCannotVoteAt(a, c)'
  <2>1. a \in Acceptor
    BY VQuorumFacts, SMTT("r10")
  <2>2. /\ votes[a] \subseteq votes'[a]
        /\ maxBal'[a] \in Ballot \cup {-1}
        /\ maxBal'[a] >= maxBal[a]
        /\ \A vt \in votes'[a] \ votes[a] : vt[1] >= maxBal[a]
    BY <2>1, VStepFacts, SMTT("r10")
  <2>3. CASE VotedFor(a, c, v)
    BY <2>2, <2>3, SMTT("r10") DEF VotedFor
  <2>4. CASE VCannotVoteAt(a, c)
    <3>1. maxBal[a] > c
      BY <2>4, SMTT("r10") DEF VCannotVoteAt
    <3>2. maxBal[a] \in Ballot \cup {-1}
      BY <2>1, SMTT("r10") DEF VTypeOK
    <3>3. maxBal'[a] > c
      BY <3>1, <3>2, <2>2, SMTT("r10") DEF Ballot
    <3>4. DidNotVoteAt(a, c)'
      <4> SUFFICES ASSUME NEW w \in Value, VotedFor(a, c, w)'
                   PROVE  FALSE
        BY SMTT("r10") DEF DidNotVoteAt
      <4>1. <<c, w>> \in votes'[a]
        BY SMTT("r10") DEF VotedFor
      <4>2. <<c, w>> \notin votes[a]
        BY <2>4, SMTT("r10") DEF VCannotVoteAt, DidNotVoteAt, VotedFor
      <4>3. c >= maxBal[a]
        BY <4>1, <4>2, <2>2, SMTT("r10")
      <4> QED
        BY <4>3, <3>1, <3>2, SMTT("r10") DEF Ballot
    <3> QED
      BY <3>3, <3>4, SMTT("r10") DEF VCannotVoteAt
  <2> QED
    BY <2>3, <2>4, <1>1, SMTT("r10")
<1> QED
  BY <1>2, SMTT("r10") DEF VNoneOtherChoosableAt

LEMMA VInitInv == Init => VInv
BY SMTT("r10") DEF Init, VInv, VTypeOK, VVotesSafe, VOneValuePerBallot, VotedFor

LEMMA VInvInductive ==
  ASSUME VInv, [Next]_<<votes, maxBal>>
  PROVE  VInv'
<1> USE DEF VInv
<1>1. VTypeOK'
  <2>1. CASE UNCHANGED <<votes, maxBal>>
    BY <2>1, SMTT("r10") DEF VTypeOK
  <2>2. CASE Next
    <3>1. PICK a0 \in Acceptor, b0 \in Ballot :
            \/ IncreaseMaxBal(a0, b0)
            \/ \E v0 \in Value : VoteFor(a0, b0, v0)
      BY <2>2, SMTT("r10") DEF Next
    <3>2. CASE IncreaseMaxBal(a0, b0)
      BY <3>2, SMTT("r10") DEF IncreaseMaxBal, VTypeOK
    <3>3. CASE \E v0 \in Value : VoteFor(a0, b0, v0)
      BY <3>3, SMTT("r10") DEF VoteFor, VTypeOK
    <3> QED
      BY <3>1, <3>2, <3>3, SMTT("r10")
  <2> QED
    BY <2>1, <2>2, SMTT("r10")
<1>2. VVotesSafe'
  <2> SUFFICES ASSUME NEW a \in Acceptor, NEW b \in Ballot, NEW v \in Value,
                      VotedFor(a, b, v)'
               PROVE  VSafeAt(b, v)'
    BY SMTT("r10") DEF VVotesSafe
  <2>1. VSafeAt(b, v)
    <3>1. CASE VotedFor(a, b, v)
      BY <3>1, SMTT("r10") DEF VVotesSafe
    <3>2. CASE ~VotedFor(a, b, v)
      <4>1. CASE UNCHANGED <<votes, maxBal>>
        BY <4>1, <3>2, SMTT("r10") DEF VotedFor
      <4>2. CASE Next
        <5>1. PICK a0 \in Acceptor, b0 \in Ballot :
                \/ IncreaseMaxBal(a0, b0)
                \/ \E v0 \in Value : VoteFor(a0, b0, v0)
          BY <4>2, SMTT("r10") DEF Next
        <5>2. CASE IncreaseMaxBal(a0, b0)
          BY <5>2, <3>2, SMTT("r10") DEF IncreaseMaxBal, VotedFor
        <5>3. CASE \E v0 \in Value : VoteFor(a0, b0, v0)
          <6>1. PICK v0 \in Value : VoteFor(a0, b0, v0)
            BY <5>3, SMTT("r10")
          <6>2. a = a0 /\ b = b0 /\ v = v0
            BY <6>1, <3>2, SMTT("r10") DEF VoteFor, VotedFor, VTypeOK
          <6>3. PICK Q \in Quorum : ShowsSafeAt(Q, b0, v0)
            BY <6>1, SMTT("r10") DEF VoteFor
          <6> QED
            BY <6>2, <6>3, VShowsSafety, SMTT("r10")
        <5> QED
          BY <5>1, <5>2, <5>3, SMTT("r10")
      <4> QED
        BY <4>1, <4>2, SMTT("r10")
    <3> QED
      BY <3>1, <3>2, SMTT("r10")
  <2> QED
    BY <2>1, VSafeAtStable, SMTT("r10")
<1>3. VOneValuePerBallot'
  <2> SUFFICES ASSUME NEW a1 \in Acceptor, NEW a2 \in Acceptor, NEW b \in Ballot,
                      NEW v1 \in Value, NEW v2 \in Value,
                      VotedFor(a1, b, v1)', VotedFor(a2, b, v2)'
               PROVE  v1 = v2
    BY SMTT("r10") DEF VOneValuePerBallot
  <2>1. CASE UNCHANGED <<votes, maxBal>>
    BY <2>1, SMTT("r10") DEF VOneValuePerBallot, VotedFor
  <2>2. CASE Next
    <3>1. PICK a0 \in Acceptor, b0 \in Ballot :
            \/ IncreaseMaxBal(a0, b0)
            \/ \E v0 \in Value : VoteFor(a0, b0, v0)
      BY <2>2, SMTT("r10") DEF Next
    <3>2. CASE IncreaseMaxBal(a0, b0)
      BY <3>2, SMTT("r10") DEF IncreaseMaxBal, VOneValuePerBallot, VotedFor
    <3>3. CASE \E v0 \in Value : VoteFor(a0, b0, v0)
      <4>1. PICK v0 \in Value : VoteFor(a0, b0, v0)
        BY <3>3, SMTT("r10")
      <4>2. \A a \in Acceptor, w \in Value :
               VotedFor(a, b, w)' <=> (VotedFor(a, b, w) \/ (a = a0 /\ b = b0 /\ w = v0))
        BY <4>1, SMTT("r10") DEF VoteFor, VotedFor, VTypeOK
      <4>3. CASE b = b0
        <5>1. \A a \in Acceptor, w \in Value : VotedFor(a, b, w)' => w = v0
          <6> SUFFICES ASSUME NEW a \in Acceptor, NEW w \in Value, VotedFor(a, b, w)'
                       PROVE  w = v0
            BY SMTT("r10")
          <6>1. CASE a = a0 /\ w = v0
            BY <6>1, SMTT("r10")
          <6>2. CASE ~(a = a0 /\ w = v0)
            <7>1. VotedFor(a, b, w)
              BY <4>2, <6>2, <4>3, SMTT("r10")
            <7>2. CASE a = a0
              BY <7>1, <7>2, <4>1, <4>3, SMTT("r10") DEF VoteFor, VotedFor
            <7>3. CASE a # a0
              BY <7>1, <7>3, <4>1, <4>3, SMTT("r10") DEF VoteFor, VotedFor
            <7> QED
              BY <7>2, <7>3, SMTT("r10")
          <6> QED
            BY <6>1, <6>2, SMTT("r10")
        <5> QED
          BY <5>1, SMTT("r10")
      <4>4. CASE b # b0
        BY <4>2, <4>4, SMTT("r10") DEF VOneValuePerBallot
      <4> QED
        BY <4>3, <4>4, SMTT("r10")
    <3> QED
      BY <3>1, <3>2, <3>3, SMTT("r10")
  <2> QED
    BY <2>1, <2>2, SMTT("r10")
<1> QED
  BY <1>1, <1>2, <1>3, SMTT("r10")

LEMMA VInvariance == Spec => []VInv
<1>1. Init => VInv
  BY VInitInv, SMTT("r10")
<1>2. VInv /\ [Next]_<<votes, maxBal>> => VInv'
  BY VInvInductive, SMTT("r10")
<1> QED
  BY <1>1, <1>2, PTL DEF Spec

LEMMA VInvImpliesUnique == VInv => VChosenUnique
<1> SUFFICES ASSUME VInv, NEW v \in chosen, NEW w \in chosen
             PROVE  v = w
  BY SMTT("r10") DEF VChosenUnique
<1>0. VOneValuePerBallot /\ VVotesSafe
  BY SMTT("r10") DEF VInv
<1>1. ASSUME NEW c1 \in Ballot, NEW c2 \in Ballot, NEW x \in Value, NEW y \in Value,
             c1 <= c2, ChosenAt(c1, x), ChosenAt(c2, y)
      PROVE  x = y
  <2>1. PICK Q1 \in Quorum : \A a \in Q1 : VotedFor(a, c1, x)
    BY <1>1, SMTT("r10") DEF ChosenAt
  <2>2. PICK Q2 \in Quorum : \A a \in Q2 : VotedFor(a, c2, y)
    BY <1>1, SMTT("r10") DEF ChosenAt
  <2>3. CASE c1 = c2
    <3>1. PICK a \in Q1 \cap Q2 : TRUE
      BY QuorumAssumption, SMTT("r10")
    <3>2. a \in Acceptor
      BY <3>1, VQuorumFacts, SMTT("r10")
    <3> QED
      BY <3>1, <3>2, <2>1, <2>2, <2>3, <1>0, SMTT("r10") DEF VOneValuePerBallot
  <2>4. CASE c1 < c2
    <3>1. PICK a2 \in Q2 : TRUE
      BY VQuorumFacts, SMTT("r10")
    <3>2. a2 \in Acceptor
      BY VQuorumFacts, SMTT("r10")
    <3>3. VSafeAt(c2, y)
      BY <3>1, <3>2, <2>2, <1>0, SMTT("r10") DEF VVotesSafe
    <3>4. c1 \in 0..(c2-1)
      BY <2>4, SMTT("r10") DEF Ballot
    <3>5. VNoneOtherChoosableAt(c1, y)
      BY <3>3, <3>4, SMTT("r10") DEF VSafeAt
    <3>6. PICK Q \in Quorum : \A a \in Q : VotedFor(a, c1, y) \/ VCannotVoteAt(a, c1)
      BY <3>5, SMTT("r10") DEF VNoneOtherChoosableAt
    <3>7. PICK a \in Q1 \cap Q : TRUE
      BY QuorumAssumption, SMTT("r10")
    <3>8. VotedFor(a, c1, x)
      BY <2>1, <3>7, SMTT("r10")
    <3>9. ~VCannotVoteAt(a, c1)
      BY <3>8, SMTT("r10") DEF VCannotVoteAt, DidNotVoteAt
    <3>10. VotedFor(a, c1, y)
      BY <3>6, <3>7, <3>9, SMTT("r10")
    <3>11. a \in Acceptor
      BY <3>7, VQuorumFacts, SMTT("r10")
    <3> QED
      BY <3>8, <3>10, <3>11, <1>0, SMTT("r10") DEF VOneValuePerBallot
  <2> QED
    BY <2>3, <2>4, <1>1, SMTT("r10") DEF Ballot
<1>2. PICK b1 \in Ballot : ChosenAt(b1, v)
  BY SMTT("r10") DEF chosen
<1>3. PICK b2 \in Ballot : ChosenAt(b2, w)
  BY SMTT("r10") DEF chosen
<1>4. v \in Value /\ w \in Value
  BY SMTT("r10") DEF chosen
<1>5. CASE b1 <= b2
  BY <1>1, <1>2, <1>3, <1>4, <1>5, SMTT("r10")
<1>6. CASE b2 <= b1
  BY <1>1, <1>2, <1>3, <1>4, <1>6, SMTT("r10")
<1> QED
  BY <1>5, <1>6, SMTT("r10") DEF Ballot

LEMMA VChosenMonotone ==
  ASSUME VTypeOK, [Next]_<<votes, maxBal>>
  PROVE  chosen \subseteq chosen'
<1> SUFFICES ASSUME NEW v \in chosen PROVE v \in chosen'
  BY SMTT("r10")
<1>1. PICK b \in Ballot : ChosenAt(b, v)
  BY SMTT("r10") DEF chosen
<1>2. PICK Q \in Quorum : \A a \in Q : VotedFor(a, b, v)
  BY <1>1, SMTT("r10") DEF ChosenAt
<1>3. \A a \in Q : VotedFor(a, b, v)'
  <2> SUFFICES ASSUME NEW a \in Q PROVE VotedFor(a, b, v)'
    BY SMTT("r10")
  <2>1. a \in Acceptor
    BY VQuorumFacts, SMTT("r10")
  <2>2. votes[a] \subseteq votes'[a]
    BY <2>1, VStepFacts, SMTT("r10")
  <2> QED
    BY <2>2, <1>2, SMTT("r10") DEF VotedFor
<1>4. ChosenAt(b, v)'
  BY <1>3, SMTT("r10") DEF ChosenAt
<1>5. v \in Value
  BY SMTT("r10") DEF chosen
<1> QED
  BY <1>4, <1>5, SMTT("r10") DEF chosen
\* END AGENT HELPERS

THEOREM QuorumNonEmpty == \A Q \in Quorum : Q # {}
\* BEGIN AGENT PROOF tlaplus_examples_Paxos/Voting_QuorumNonEmpty.tla
BY VQuorumFacts, SMTT("r10")
\* END AGENT PROOF tlaplus_examples_Paxos/Voting_QuorumNonEmpty.tla

THEOREM Spec => C!Spec
\* BEGIN AGENT PROOF tlaplus_examples_Paxos/Voting_C_Spec.tla
<1>1. Init => C!Init
  <2> SUFFICES ASSUME Init PROVE chosen = {}
    BY SMTT("r10") DEF C!Init
  <2>1. ASSUME NEW v \in chosen PROVE FALSE
    <3>1. PICK b \in Ballot : ChosenAt(b, v)
      BY SMTT("r10") DEF chosen
    <3>2. PICK Q \in Quorum : \A a \in Q : VotedFor(a, b, v)
      BY <3>1, SMTT("r10") DEF ChosenAt
    <3>3. PICK a \in Q : TRUE
      BY QuorumNonEmpty, SMTT("r10")
    <3>4. a \in Acceptor
      BY VQuorumFacts, SMTT("r10")
    <3> QED
      BY <3>2, <3>3, <3>4, SMTT("r10") DEF Init, VotedFor
  <2> QED
    BY <2>1, SMTT("r10")
<1>2. VInv /\ VChosenUnique' /\ [Next]_<<votes, maxBal>> => [C!Next]_chosen
  <2> SUFFICES ASSUME VInv, VChosenUnique', [Next]_<<votes, maxBal>>
               PROVE  [C!Next]_chosen
    BY SMTT("r10")
  <2>1. chosen \subseteq chosen'
    BY VChosenMonotone, SMTT("r10") DEF VInv
  <2>2. \A v, w \in chosen' : v = w
    BY SMTT("r10") DEF VChosenUnique
  <2>3. CASE chosen = {}
    <3>1. CASE chosen' = {}
      BY <2>3, <3>1, SMTT("r10")
    <3>2. CASE chosen' # {}
      <4>1. PICK v \in chosen' : TRUE
        BY <3>2, SMTT("r10")
      <4>2. v \in Value
        BY <4>1, SMTT("r10") DEF chosen
      <4>3. chosen' = {v}
        BY <2>2, <4>1, SMTT("r10")
      <4> QED
        BY <2>3, <4>2, <4>3, SMTT("r10") DEF C!Next
    <3> QED
      BY <3>1, <3>2, SMTT("r10")
  <2>4. CASE chosen # {}
    <3>1. PICK x \in chosen : TRUE
      BY <2>4, SMTT("r10")
    <3>2. chosen' = chosen
      BY <2>1, <2>2, <3>1, SMTT("r10")
    <3> QED
      BY <3>2, SMTT("r10")
  <2> QED
    BY <2>3, <2>4, SMTT("r10")
<1>3. Spec => []VChosenUnique
  <2>1. VInv => VChosenUnique
    BY VInvImpliesUnique, SMTT("r10")
  <2> QED
    BY <2>1, VInvariance, PTL
<1> QED
  BY <1>1, <1>2, <1>3, VInvariance, PTL DEF Spec, C!Spec
\* END AGENT PROOF tlaplus_examples_Paxos/Voting_C_Spec.tla
====
