---- MODULE PaxosProof ----
EXTENDS PaxosProofDefs

\* BEGIN AGENT HELPERS
USE DEF Ballot

PxQ1b(Q, b) == {m \in msgs : /\ m[1] = "1b"
                              /\ m[2] \in Q
                              /\ m[3] = b}

PxQ1bv(Q, b) == {m \in PxQ1b(Q, b) : m[4] \geq 0}

PxInv1 == TypeOK /\ StructOK1

LEMMA PxMsgType ==
  ASSUME TypeOK, NEW m \in msgs
  PROVE  /\ m[1] = "1a" => /\ m = <<"1a", m[2]>>
                           /\ m[2] \in Ballot
         /\ m[1] = "1b" => /\ m = <<"1b", m[2], m[3], m[4], m[5]>>
                           /\ m[2] \in Acceptor
                           /\ m[3] \in Ballot
                           /\ m[4] \in Ballot \cup {-1}
                           /\ m[5] \in Value \cup {None}
         /\ m[1] = "2a" => /\ m = <<"2a", m[2], m[3]>>
                           /\ m[2] \in Ballot
                           /\ m[3] \in Value
         /\ m[1] = "2b" => /\ m = <<"2b", m[2], m[3], m[4]>>
                           /\ m[2] \in Acceptor
                           /\ m[3] \in Ballot
                           /\ m[4] \in Value
  BY SMTT("r10") DEF TypeOK, Message

LEMMA PxVotesMem ==
  ASSUME NEW a \in Acceptor, NEW p
  PROVE  p \in votes[a] <=> \E mm \in msgs : /\ mm[1] = "2b"
                                             /\ mm[2] = a
                                             /\ p = <<mm[3], mm[4]>>
  BY SMTT("r10") DEF votes

LEMMA PxVotesFcn == votes = [x \in Acceptor |-> votes[x]]
  BY SMTT("r10") DEF votes

LEMMA PxVotesSame ==
  ASSUME NEW m, msgs' = msgs \cup {m}, m[1] # "2b"
  PROVE  votes' = votes
  BY SMTT("r10") DEF votes

LEMMA PxVotesAdd ==
  ASSUME NEW a \in Acceptor, NEW bb, NEW vv,
         msgs' = msgs \cup {<<"2b", a, bb, vv>>}
  PROVE  /\ \A x \in Acceptor : votes'[x] = IF x = a THEN votes[a] \cup {<<bb, vv>>}
                                                     ELSE votes[x]
         /\ votes' = [votes EXCEPT ![a] = votes[a] \cup {<<bb, vv>>}]
<1>1. \A x \in Acceptor : votes'[x] = IF x = a THEN votes[a] \cup {<<bb, vv>>}
                                               ELSE votes[x]
  <2> SUFFICES ASSUME NEW x \in Acceptor
               PROVE  votes'[x] = IF x = a THEN votes[a] \cup {<<bb, vv>>}
                                           ELSE votes[x]
    BY SMTT("r10")
  <2>1. votes'[x] = {<<mm[3], mm[4]>> : mm \in {mm \in msgs' : mm[1] = "2b" /\ mm[2] = x}}
    BY SMTT("r10") DEF votes
  <2>2. votes[x] = {<<mm[3], mm[4]>> : mm \in {mm \in msgs : mm[1] = "2b" /\ mm[2] = x}}
    BY SMTT("r10") DEF votes
  <2>3. CASE x = a
    <3>1. {mm \in msgs' : mm[1] = "2b" /\ mm[2] = x}
             = {mm \in msgs : mm[1] = "2b" /\ mm[2] = x} \cup {<<"2b", a, bb, vv>>}
      BY <2>3, SMTT("r10")
    <3>2. \A MS : {<<mm[3], mm[4]>> : mm \in MS \cup {<<"2b", a, bb, vv>>}}
                     = {<<mm[3], mm[4]>> : mm \in MS} \cup {<<bb, vv>>}
      BY SMTT("r10")
    <3>3. QED
      BY <2>1, <2>2, <2>3, <3>1, <3>2, SMTT("r10")
  <2>4. CASE x # a
    <3>1. {mm \in msgs' : mm[1] = "2b" /\ mm[2] = x}
             = {mm \in msgs : mm[1] = "2b" /\ mm[2] = x}
      BY <2>4, SMTT("r10")
    <3>2. QED
      BY <2>1, <2>2, <2>4, <3>1, SMTT("r10")
  <2> QED
    BY <2>3, <2>4, SMTT("r10")
<1>2. votes' = [x \in Acceptor |-> votes'[x]] /\ DOMAIN votes = Acceptor
  BY SMTT("r10") DEF votes
<1>3. votes' = [votes EXCEPT ![a] = votes[a] \cup {<<bb, vv>>}]
  BY <1>1, <1>2, SMTT("r10")
<1> QED
  BY <1>1, <1>3, SMTT("r10")

LEMMA PxTypeOKStep ==
  ASSUME TypeOK, [Next]_vars
  PROVE  TypeOK'
<1>1. CASE \E b \in Ballot : Phase1a(b)
  <2>1. PICK b \in Ballot : Phase1a(b)
    BY <1>1, SMTT("r10")
  <2> QED
    BY <2>1, SMTT("r10") DEF Phase1a, Send, TypeOK, Message
<1>2. CASE \E b \in Ballot : \E v \in Value : Phase2a(b, v)
  <2>1. PICK b \in Ballot, v \in Value : Phase2a(b, v)
    BY <1>2, SMTT("r10")
  <2> QED
    BY <2>1, SMTT("r10") DEF Phase2a, Send, TypeOK, Message
<1>3. CASE \E a \in Acceptor : Phase1b(a)
  <2>1. PICK a \in Acceptor : Phase1b(a)
    BY <1>3, SMTT("r10")
  <2>2. PICK m \in msgs : /\ m[1] = "1a"
                          /\ m[2] > maxBal[a]
                          /\ maxBal' = [maxBal EXCEPT ![a] = m[2]]
                          /\ Send(<<"1b", a, m[2], maxVBal[a], maxVal[a]>>)
    BY <2>1, SMTT("r10") DEF Phase1b
  <2>3. m[2] \in Ballot
    BY <2>2, PxMsgType, SMTT("r10")
  <2>4. UNCHANGED <<maxVBal, maxVal>>
    BY <2>1, SMTT("r10") DEF Phase1b
  <2> QED
    BY <2>2, <2>3, <2>4, SMTT("r10") DEF Send, TypeOK, Message
<1>4. CASE \E a \in Acceptor : Phase2b(a)
  <2>1. PICK a \in Acceptor : Phase2b(a)
    BY <1>4, SMTT("r10")
  <2>2. PICK m \in msgs : /\ m[1] = "2a"
                          /\ m[2] \geq maxBal[a]
                          /\ maxBal' = [maxBal EXCEPT ![a] = m[2]]
                          /\ maxVBal' = [maxVBal EXCEPT ![a] = m[2]]
                          /\ maxVal' = [maxVal EXCEPT ![a] = m[3]]
                          /\ Send(<<"2b", a, m[2], m[3]>>)
    BY <2>1, SMTT("r10") DEF Phase2b
  <2>3. m[2] \in Ballot /\ m[3] \in Value
    BY <2>2, PxMsgType, SMTT("r10")
  <2> QED
    BY <2>2, <2>3, SMTT("r10") DEF Send, TypeOK, Message
<1>5. CASE UNCHANGED vars
  BY <1>5, SMTT("r10") DEF vars, TypeOK
<1> QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, SMTT("r10") DEF Next

LEMMA PxPhase2aQ ==
  ASSUME NEW b, NEW v, Phase2a(b, v)
  PROVE  \E Q \in Quorum :
            /\ \A a \in Q : \E m \in PxQ1b(Q, b) : m[2] = a
            /\ \/ PxQ1bv(Q, b) = {}
               \/ \E m \in PxQ1bv(Q, b) : /\ m[5] = v
                                          /\ \A mm \in PxQ1bv(Q, b) : m[4] \geq mm[4]
  BY SMTT("r10") DEF Phase2a, PxQ1b, PxQ1bv

LEMMA PxSafeDown ==
  ASSUME Inv, NEW b \in Ballot, NEW v \in Value
  PROVE  \A c \in Nat : (c \geq b /\ \E Q \in Quorum : V!ShowsSafeAt(Q, c, v))
                          => \E Q \in Quorum : V!ShowsSafeAt(Q, b, v)
<1> DEFINE PxSafeP(c) == (c \geq b /\ \E Q \in Quorum : V!ShowsSafeAt(Q, c, v))
                          => \E Q \in Quorum : V!ShowsSafeAt(Q, b, v)
<1>0. TypeOK /\ StructOK3 /\ StructOK4
  BY SMTT("r10") DEF Inv
<1>1. \A c \in Nat : (\A d \in 0..(c-1) : PxSafeP(d)) => PxSafeP(c)
  <2> SUFFICES ASSUME NEW c \in Nat, \A d \in 0..(c-1) : PxSafeP(d),
                      c \geq b, NEW Q \in Quorum, V!ShowsSafeAt(Q, c, v)
               PROVE  \E QQ \in Quorum : V!ShowsSafeAt(QQ, b, v)
    BY SMTT("r10")
  <2>1. CASE c = b
    BY <2>1, SMTT("r10")
  <2>2. CASE c # b
    <3>1. PICK c0 \in -1..(c-1) :
             /\ (c0 # -1) => \E a \in Q : V!VotedFor(a, c0, v)
             /\ \A d \in (c0+1)..(c-1), a \in Q : V!DidNotVoteAt(a, d)
      BY SMTT("r10") DEF V!ShowsSafeAt
    <3>2. \A a \in Q : maxBal[a] \geq c
      BY SMTT("r10") DEF V!ShowsSafeAt
    <3>3. CASE c0 < b
      <4>1. c0 \in -1..(b-1)
        BY <3>3, SMTT("r10")
      <4>2. \A a \in Q : maxBal[a] \geq b
        BY <3>2, <1>0, QuorumAssumption, SMTT("r10") DEF TypeOK
      <4>3. \A d \in (c0+1)..(b-1), a \in Q : V!DidNotVoteAt(a, d)
        BY <3>1, <3>3, SMTT("r10")
      <4>4. V!ShowsSafeAt(Q, b, v)
        BY <3>1, <4>1, <4>2, <4>3, SMTT("r10") DEF V!ShowsSafeAt
      <4> QED
        BY <4>4, SMTT("r10")
    <3>4. CASE c0 \geq b
      <4>1. PICK a \in Q : V!VotedFor(a, c0, v)
        BY <3>1, <3>4, SMTT("r10")
      <4>2. a \in Acceptor
        BY QuorumAssumption, SMTT("r10")
      <4>3. PICK m2b \in msgs : /\ m2b[1] = "2b"
                                /\ m2b[2] = a
                                /\ <<c0, v>> = <<m2b[3], m2b[4]>>
        BY <4>1, <4>2, PxVotesMem, SMTT("r10") DEF V!VotedFor
      <4>4. PICK m2a \in msgs : /\ m2a[1] = "2a"
                                /\ m2a[2] = c0
                                /\ m2a[3] = v
        BY <1>0, <4>3, SMTT("r10") DEF StructOK4
      <4>5. \E QQ \in Quorum : V!ShowsSafeAt(QQ, c0, v)
        BY <1>0, <4>4, SMTT("r10") DEF StructOK3
      <4>6. c0 \in 0..(c-1)
        BY <3>4, SMTT("r10")
      <4>7. PxSafeP(c0)
        BY <4>6, SMTT("r10")
      <4> QED
        BY <4>5, <4>7, <3>4, SMTT("r10")
    <3> QED
      BY <3>1, <3>3, <3>4, SMTT("r10")
  <2> QED
    BY <2>1, <2>2, SMTT("r10")
<1>2. \A c \in Nat : PxSafeP(c)
  <2> HIDE DEF PxSafeP
  <2> QED
    BY <1>1, GeneralNatInduction, IsaM("blast")
<1> QED
  BY <1>2, SMTT("r10")
\* END AGENT HELPERS

THEOREM Spec => []StructOK1
\* BEGIN AGENT PROOF Consensus/PaxosProof_StructOK1.tla
<1>1. Init => PxInv1
  BY SMTT("r10") DEF Init, PxInv1, TypeOK, StructOK1
<1>2. PxInv1 /\ [Next]_vars => PxInv1'
  <2> SUFFICES ASSUME PxInv1, [Next]_vars
               PROVE  PxInv1'
    BY SMTT("r10")
  <2>0. TypeOK /\ StructOK1
    BY SMTT("r10") DEF PxInv1
  <2>1. TypeOK'
    BY <2>0, PxTypeOKStep, SMTT("r10")
  <2>2. CASE \E b \in Ballot : Phase1a(b)
    <3>1. PICK b \in Ballot : Phase1a(b)
      BY <2>2, SMTT("r10")
    <3>2. votes' = votes
      BY <3>1, PxVotesSame, SMTT("r10") DEF Phase1a, Send
    <3>3. UNCHANGED <<maxVBal, maxVal>>
      BY <3>1, SMTT("r10") DEF Phase1a
    <3> QED
      BY <2>0, <2>1, <3>2, <3>3, SMTT("r10") DEF PxInv1, StructOK1
  <2>3. CASE \E b \in Ballot : \E v \in Value : Phase2a(b, v)
    <3>1. PICK b \in Ballot, v \in Value : Phase2a(b, v)
      BY <2>3, SMTT("r10")
    <3>2. votes' = votes
      BY <3>1, PxVotesSame, SMTT("r10") DEF Phase2a, Send
    <3>3. UNCHANGED <<maxVBal, maxVal>>
      BY <3>1, SMTT("r10") DEF Phase2a
    <3> QED
      BY <2>0, <2>1, <3>2, <3>3, SMTT("r10") DEF PxInv1, StructOK1
  <2>4. CASE \E a \in Acceptor : Phase1b(a)
    <3>1. PICK a \in Acceptor : Phase1b(a)
      BY <2>4, SMTT("r10")
    <3>2. PICK m \in msgs : /\ m[1] = "1a"
                            /\ Send(<<"1b", a, m[2], maxVBal[a], maxVal[a]>>)
      BY <3>1, SMTT("r10") DEF Phase1b
    <3>3. votes' = votes
      BY <3>2, PxVotesSame, SMTT("r10") DEF Send
    <3>4. UNCHANGED <<maxVBal, maxVal>>
      BY <3>1, SMTT("r10") DEF Phase1b
    <3> QED
      BY <2>0, <2>1, <3>3, <3>4, SMTT("r10") DEF PxInv1, StructOK1
  <2>5. CASE \E a \in Acceptor : Phase2b(a)
    <3>1. PICK a \in Acceptor : Phase2b(a)
      BY <2>5, SMTT("r10")
    <3>2. PICK m \in msgs : /\ m[1] = "2a"
                            /\ m[2] \geq maxBal[a]
                            /\ maxBal' = [maxBal EXCEPT ![a] = m[2]]
                            /\ maxVBal' = [maxVBal EXCEPT ![a] = m[2]]
                            /\ maxVal' = [maxVal EXCEPT ![a] = m[3]]
                            /\ Send(<<"2b", a, m[2], m[3]>>)
      BY <3>1, SMTT("r10") DEF Phase2b
    <3>3. m[2] \in Ballot /\ m[3] \in Value
      BY <2>0, <3>2, PxMsgType, SMTT("r10")
    <3>4. \A x \in Acceptor : votes'[x] = IF x = a THEN votes[a] \cup {<<m[2], m[3]>>}
                                                   ELSE votes[x]
      BY <3>2, PxVotesAdd, SMTT("r10") DEF Send
    <3>5. ASSUME NEW x \in Acceptor
          PROVE  IF maxVBal'[x] = -1 THEN maxVal'[x] = None
                                     ELSE <<maxVBal'[x], maxVal'[x]>> \in votes'[x]
      <4>1. CASE x = a
        <5>1. maxVBal'[x] = m[2] /\ maxVal'[x] = m[3]
          BY <2>0, <3>2, <4>1, SMTT("r10") DEF TypeOK
        <5>2. m[2] # -1
          BY <3>3, SMTT("r10")
        <5> QED
          BY <3>4, <4>1, <5>1, <5>2, SMTT("r10")
      <4>2. CASE x # a
        <5>1. maxVBal'[x] = maxVBal[x] /\ maxVal'[x] = maxVal[x]
          BY <2>0, <3>2, <4>2, SMTT("r10") DEF TypeOK
        <5>2. votes'[x] = votes[x]
          BY <3>4, <4>2, SMTT("r10")
        <5> QED
          BY <2>0, <5>1, <5>2, SMTT("r10") DEF StructOK1
      <4> QED
        BY <4>1, <4>2, SMTT("r10")
    <3> QED
      BY <2>1, <3>5, SMTT("r10") DEF PxInv1, StructOK1
  <2>6. CASE UNCHANGED vars
    <3>1. msgs' = msgs /\ maxVBal' = maxVBal /\ maxVal' = maxVal
      BY <2>6, SMTT("r10") DEF vars
    <3>2. votes' = votes
      BY <3>1, SMTT("r10") DEF votes
    <3> QED
      BY <2>0, <2>1, <3>1, <3>2, SMTT("r10") DEF PxInv1, StructOK1
  <2> QED
    BY <2>2, <2>3, <2>4, <2>5, <2>6, SMTT("r10") DEF Next
<1>3. PxInv1 => StructOK1
  BY SMTT("r10") DEF PxInv1
<1> QED
  BY <1>1, <1>2, <1>3, PTL DEF Spec
\* END AGENT PROOF Consensus/PaxosProof_StructOK1.tla

THEOREM \A b \in Ballot, v \in Value : 
            Phase2a(b,v) /\ Inv => \E Q \in Quorum : V!ShowsSafeAt(Q,b,v)
\* BEGIN AGENT PROOF Consensus/PaxosProof_line91.tla
<1> SUFFICES ASSUME NEW b \in Ballot, NEW v \in Value, Phase2a(b,v), Inv
             PROVE  \E Q \in Quorum : V!ShowsSafeAt(Q,b,v)
  BY SMTT("r10")
<1>0. TypeOK /\ StructOK2 /\ StructOK5
  BY SMTT("r10") DEF Inv
<1>1. PICK Q \in Quorum :
         /\ \A a \in Q : \E m \in PxQ1b(Q, b) : m[2] = a
         /\ \/ PxQ1bv(Q, b) = {}
            \/ \E m \in PxQ1bv(Q, b) : /\ m[5] = v
                                       /\ \A mm \in PxQ1bv(Q, b) : m[4] \geq mm[4]
  BY PxPhase2aQ, SMTT("r10")
<1>2. \A a \in Q : maxBal[a] \geq b
  <2> SUFFICES ASSUME NEW a \in Q
               PROVE  maxBal[a] \geq b
    BY SMTT("r10")
  <2>1. PICK m \in PxQ1b(Q, b) : m[2] = a
    BY <1>1, SMTT("r10")
  <2>2. m \in msgs /\ m[1] = "1b" /\ m[3] = b
    BY <2>1, SMTT("r10") DEF PxQ1b
  <2> QED
    BY <1>0, <2>1, <2>2, SMTT("r10") DEF StructOK2
<1>3. CASE PxQ1bv(Q, b) = {}
  <2>1. \A d \in 0..(b-1), a \in Q : V!DidNotVoteAt(a, d)
    <3> SUFFICES ASSUME NEW d \in 0..(b-1), NEW a \in Q
                 PROVE  V!DidNotVoteAt(a, d)
      BY SMTT("r10")
    <3>1. PICK m \in PxQ1b(Q, b) : m[2] = a
      BY <1>1, SMTT("r10")
    <3>2. m \in msgs /\ m[1] = "1b" /\ m[3] = b
      BY <3>1, SMTT("r10") DEF PxQ1b
    <3>3. m[4] \in Ballot \cup {-1}
      BY <1>0, <3>2, PxMsgType, SMTT("r10")
    <3>4. ~(m[4] \geq 0)
      BY <1>3, <3>1, SMTT("r10") DEF PxQ1bv
    <3>5. m[4] < d /\ d < m[3] /\ d \in Ballot
      BY <3>2, <3>3, <3>4, SMTT("r10")
    <3>6. \A w \in Value : ~ <<d, w>> \in votes[m[2]]
      BY <1>0, <3>2, <3>5, SMTT("r10") DEF StructOK5
    <3> QED
      BY <3>1, <3>6, SMTT("r10") DEF V!DidNotVoteAt, V!VotedFor
  <2>2. -1 \in -1..(b-1)
    BY SMTT("r10")
  <2>3. \A d \in (-1+1)..(b-1), a \in Q : V!DidNotVoteAt(a, d)
    BY <2>1, SMTT("r10")
  <2>4. V!ShowsSafeAt(Q, b, v)
    BY <1>2, <2>2, <2>3, SMTT("r10") DEF V!ShowsSafeAt
  <2> QED
    BY <2>4, SMTT("r10")
<1>4. CASE \E m \in PxQ1bv(Q, b) : /\ m[5] = v
                                   /\ \A mm \in PxQ1bv(Q, b) : m[4] \geq mm[4]
  <2>1. PICK m \in PxQ1bv(Q, b) : /\ m[5] = v
                                  /\ \A mm \in PxQ1bv(Q, b) : m[4] \geq mm[4]
    BY <1>4, SMTT("r10")
  <2>2. m \in msgs /\ m[1] = "1b" /\ m[2] \in Q /\ m[3] = b /\ m[4] \geq 0
    BY <2>1, SMTT("r10") DEF PxQ1bv, PxQ1b
  <2>3. m[4] \in Ballot /\ m[2] \in Acceptor
    BY <1>0, <2>2, PxMsgType, SMTT("r10")
  <2>4. <<m[4], v>> \in votes[m[2]]
    BY <1>0, <2>1, <2>2, SMTT("r10") DEF StructOK2
  <2>5. CASE m[4] < b
    <3>1. \A d \in (m[4]+1)..(b-1), a \in Q : V!DidNotVoteAt(a, d)
      <4> SUFFICES ASSUME NEW d \in (m[4]+1)..(b-1), NEW a \in Q
                   PROVE  V!DidNotVoteAt(a, d)
        BY SMTT("r10")
      <4>1. PICK ma \in PxQ1b(Q, b) : ma[2] = a
        BY <1>1, SMTT("r10")
      <4>2. ma \in msgs /\ ma[1] = "1b" /\ ma[3] = b
        BY <4>1, SMTT("r10") DEF PxQ1b
      <4>3. ma[4] \in Ballot \cup {-1}
        BY <1>0, <4>2, PxMsgType, SMTT("r10")
      <4>4. ma[4] \leq m[4]
        <5>1. CASE ma[4] \geq 0
          <6>1. ma \in PxQ1bv(Q, b)
            BY <4>1, <5>1, SMTT("r10") DEF PxQ1bv
          <6> QED
            BY <2>1, <6>1, SMTT("r10")
        <5>2. CASE ~(ma[4] \geq 0)
          BY <5>2, <4>3, <2>3, SMTT("r10")
        <5> QED
          BY <5>1, <5>2, SMTT("r10")
      <4>5. ma[4] < d /\ d < ma[3] /\ d \in Ballot
        BY <4>2, <4>3, <4>4, <2>3, SMTT("r10")
      <4>6. \A w \in Value : ~ <<d, w>> \in votes[ma[2]]
        BY <1>0, <4>2, <4>5, SMTT("r10") DEF StructOK5
      <4> QED
        BY <4>1, <4>6, SMTT("r10") DEF V!DidNotVoteAt, V!VotedFor
    <3>2. m[4] \in -1..(b-1)
      BY <2>3, <2>5, SMTT("r10")
    <3>3. (m[4] # -1) => \E a \in Q : V!VotedFor(a, m[4], v)
      BY <2>2, <2>4, SMTT("r10") DEF V!VotedFor
    <3>4. V!ShowsSafeAt(Q, b, v)
      BY <1>2, <3>1, <3>2, <3>3, SMTT("r10") DEF V!ShowsSafeAt
    <3> QED
      BY <3>4, SMTT("r10")
  <2>6. CASE m[4] \geq b
    <3>1. PICK m2b \in msgs : /\ m2b[1] = "2b"
                              /\ m2b[2] = m[2]
                              /\ <<m[4], v>> = <<m2b[3], m2b[4]>>
      BY <2>3, <2>4, PxVotesMem, SMTT("r10")
    <3>2. PICK m2a \in msgs : /\ m2a[1] = "2a"
                              /\ m2a[2] = m[4]
                              /\ m2a[3] = v
      BY <3>1, SMTT("r10") DEF Inv, StructOK4
    <3>3. \E QQ \in Quorum : V!ShowsSafeAt(QQ, m[4], v)
      BY <3>2, SMTT("r10") DEF Inv, StructOK3
    <3> QED
      BY <2>3, <2>6, <3>3, PxSafeDown, SMTT("r10")
  <2> QED
    BY <2>3, <2>5, <2>6, SMTT("r10")
<1> QED
  BY <1>1, <1>3, <1>4, SMTT("r10")
\* END AGENT PROOF Consensus/PaxosProof_line91.tla

THEOREM Next /\ Inv => V!Next \/ UNCHANGED <<votes,maxBal>>
\* BEGIN AGENT PROOF Consensus/PaxosProof_line130.tla
<1> SUFFICES ASSUME Next, Inv
             PROVE  V!Next \/ UNCHANGED <<votes,maxBal>>
  BY SMTT("r10")
<1>0. TypeOK /\ StructOK3 /\ StructOK4
  BY SMTT("r10") DEF Inv
<1>1. CASE \E b \in Ballot : Phase1a(b)
  <2>1. PICK b \in Ballot : Phase1a(b)
    BY <1>1, SMTT("r10")
  <2>2. votes' = votes
    BY <2>1, PxVotesSame, SMTT("r10") DEF Phase1a, Send
  <2>3. maxBal' = maxBal
    BY <2>1, SMTT("r10") DEF Phase1a
  <2> QED
    BY <2>2, <2>3, SMTT("r10")
<1>2. CASE \E b \in Ballot : \E v \in Value : Phase2a(b, v)
  <2>1. PICK b \in Ballot, v \in Value : Phase2a(b, v)
    BY <1>2, SMTT("r10")
  <2>2. votes' = votes
    BY <2>1, PxVotesSame, SMTT("r10") DEF Phase2a, Send
  <2>3. maxBal' = maxBal
    BY <2>1, SMTT("r10") DEF Phase2a
  <2> QED
    BY <2>2, <2>3, SMTT("r10")
<1>3. CASE \E a \in Acceptor : Phase1b(a)
  <2>1. PICK a \in Acceptor : Phase1b(a)
    BY <1>3, SMTT("r10")
  <2>2. PICK m \in msgs : /\ m[1] = "1a"
                          /\ m[2] > maxBal[a]
                          /\ maxBal' = [maxBal EXCEPT ![a] = m[2]]
                          /\ Send(<<"1b", a, m[2], maxVBal[a], maxVal[a]>>)
    BY <2>1, SMTT("r10") DEF Phase1b
  <2>3. m[2] \in Ballot
    BY <1>0, <2>2, PxMsgType, SMTT("r10")
  <2>4. votes' = votes
    BY <2>2, PxVotesSame, SMTT("r10") DEF Send
  <2>5. V!IncreaseMaxBal(a, m[2])
    BY <2>2, <2>4, SMTT("r10") DEF V!IncreaseMaxBal
  <2>6. m[2] \in V!Ballot
    BY <2>3, SMTT("r10") DEF V!Ballot, Ballot
  <2>7. V!Next
    BY <2>5, <2>6, SMTT("r10") DEF V!Next
  <2> QED
    BY <2>7, SMTT("r10")
<1>4. CASE \E a \in Acceptor : Phase2b(a)
  <2>1. PICK a \in Acceptor : Phase2b(a)
    BY <1>4, SMTT("r10")
  <2>2. PICK m \in msgs : /\ m[1] = "2a"
                          /\ m[2] \geq maxBal[a]
                          /\ maxBal' = [maxBal EXCEPT ![a] = m[2]]
                          /\ maxVBal' = [maxVBal EXCEPT ![a] = m[2]]
                          /\ maxVal' = [maxVal EXCEPT ![a] = m[3]]
                          /\ Send(<<"2b", a, m[2], m[3]>>)
    BY <2>1, SMTT("r10") DEF Phase2b
  <2>3. m[2] \in Ballot /\ m[3] \in Value
    BY <1>0, <2>2, PxMsgType, SMTT("r10")
  <2>4. votes' = [votes EXCEPT ![a] = votes[a] \cup {<<m[2], m[3]>>}]
    BY <2>2, PxVotesAdd, SMTT("r10") DEF Send
  <2>5. ASSUME NEW ac \in Acceptor, NEW vt \in votes[ac], vt[1] = m[2]
        PROVE  vt = <<m[2], m[3]>>
    <3>1. PICK m2b \in msgs : /\ m2b[1] = "2b"
                              /\ m2b[2] = ac
                              /\ vt = <<m2b[3], m2b[4]>>
      BY PxVotesMem, SMTT("r10")
    <3>2. PICK m2a \in msgs : /\ m2a[1] = "2a"
                              /\ m2a[2] = m2b[3]
                              /\ m2a[3] = m2b[4]
      BY <1>0, <3>1, SMTT("r10") DEF StructOK4
    <3>3. m2a[3] = m[3]
      BY <1>0, <2>2, <3>1, <3>2, <2>5, SMTT("r10") DEF StructOK3
    <3> QED
      BY <3>1, <3>2, <3>3, <2>5, SMTT("r10")
  <2>6. CASE \E vt \in votes[a] : vt[1] = m[2]
    <3>1. PICK vt \in votes[a] : vt[1] = m[2]
      BY <2>6, SMTT("r10")
    <3>2. vt = <<m[2], m[3]>>
      BY <3>1, <2>5, SMTT("r10")
    <3>3. PICK m2b \in msgs : /\ m2b[1] = "2b"
                              /\ m2b[2] = a
                              /\ vt = <<m2b[3], m2b[4]>>
      BY <3>1, PxVotesMem, SMTT("r10")
    <3>4. maxBal[a] \geq m2b[3]
      BY <1>0, <3>3, SMTT("r10") DEF StructOK4
    <3>5. maxBal[a] = m[2]
      BY <2>2, <2>3, <3>1, <3>3, <3>4, <1>0, SMTT("r10") DEF TypeOK
    <3>6. votes' = votes
      <4>1. votes[a] \cup {<<m[2], m[3]>>} = votes[a]
        BY <3>1, <3>2, SMTT("r10")
      <4>2. [votes EXCEPT ![a] = votes[a]] = votes
        BY PxVotesFcn, SMTT("r10")
      <4> QED
        BY <2>4, <4>1, <4>2, SMTT("r10")
    <3>7. maxBal' = maxBal
      BY <2>2, <3>5, <1>0, SMTT("r10") DEF TypeOK
    <3> QED
      BY <3>6, <3>7, SMTT("r10")
  <2>7. CASE ~ \E vt \in votes[a] : vt[1] = m[2]
    <3>1. V!VoteFor(a, m[2], m[3])
      <4>1. maxBal[a] \leq m[2]
        BY <2>2, <1>0, SMTT("r10") DEF TypeOK
      <4>2. \A vt \in votes[a] : vt[1] # m[2]
        BY <2>7, SMTT("r10")
      <4>3. \A ac \in Acceptor \ {a} : \A vt \in votes[ac] : (vt[1] = m[2]) => (vt[2] = m[3])
        BY <2>5, SMTT("r10")
      <4>4. \E Q \in Quorum : V!ShowsSafeAt(Q, m[2], m[3])
        BY <1>0, <2>2, SMTT("r10") DEF StructOK3
      <4> QED
        BY <2>2, <2>4, <4>1, <4>2, <4>3, <4>4, SMTT("r10") DEF V!VoteFor
    <3>2. m[2] \in V!Ballot
      BY <2>3, SMTT("r10") DEF V!Ballot, Ballot
    <3> QED
      BY <2>3, <3>1, <3>2, SMTT("r10") DEF V!Next
  <2> QED
    BY <2>6, <2>7, SMTT("r10")
<1> QED
  BY <1>1, <1>2, <1>3, <1>4, SMTT("r10") DEF Next
\* END AGENT PROOF Consensus/PaxosProof_line130.tla
====
