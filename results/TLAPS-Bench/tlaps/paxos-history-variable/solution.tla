---- MODULE PaxosHistVar ----
EXTENDS PaxosHistVarDefs

\* BEGIN AGENT HELPERS

(***************************************************************************)
(* Basic typing facts about messages in sent.                              *)
(***************************************************************************)
LEMMA PHVMsgType ==
  ASSUME TypeOK, NEW m \in sent
  PROVE  /\ m.bal \in Nat
         /\ m.type = "1b" => /\ m.maxVBal \in Nat \cup {-1}
                             /\ m.maxVal \in Values \cup {None}
                             /\ m.acc \in Acceptors
         /\ m.type = "2a" => m.val \in Values
         /\ m.type = "2b" => /\ m.val \in Values
                             /\ m.acc \in Acceptors
BY SMTT("r20") DEF TypeOK, Messages, Ballots

(***************************************************************************)
(* The invariant of a single message.                                      *)
(***************************************************************************)
PHVMsgOK(m) ==
    /\ m.type = "1b" => /\ VotedForIn(m.acc, m.maxVal, m.maxVBal) \/ m.maxVBal = -1
                        /\ \A b \in m.maxVBal+1..m.bal-1: ~\E v \in Values: VotedForIn(m.acc, v, b)
    /\ m.type = "2a" => /\ SafeAt(m.val, m.bal)
                        /\ \A m2 \in sent : (m2.type = "2a" /\ m2.bal = m.bal) => m2 = m
    /\ m.type = "2b" => \E m2 \in sent : /\ m2.type = "2a"
                                         /\ m2.bal  = m.bal
                                         /\ m2.val  = m.val

LEMMA PHVMsgInvEquiv ==
  MsgInv <=> \A m \in sent : PHVMsgOK(m)
BY Zenon DEF MsgInv, PHVMsgOK

LEMMA PHVMsgInvEquivPrimed ==
  MsgInv' <=> \A m \in sent' : PHVMsgOK(m)'
BY Zenon DEF MsgInv, PHVMsgOK

LEMMA PHVMsgInvAt ==
  ASSUME MsgInv, NEW m \in sent
  PROVE  PHVMsgOK(m)
BY PHVMsgInvEquiv, Zenon

LEMMA PHV2aUnique ==
  ASSUME MsgInv, NEW m1 \in sent, NEW m2 \in sent,
         m1.type = "2a", m2.type = "2a", m1.bal = m2.bal
  PROVE  m1 = m2
<1>1. PHVMsgOK(m1)
  BY PHVMsgInvAt, Zenon
<1>2. \A m3 \in sent : (m3.type = "2a" /\ m3.bal = m1.bal) => m3 = m1
  BY <1>1, Zenon DEF PHVMsgOK
<1> QED
  BY <1>2, Zenon

(***************************************************************************)
(* Two votes cast in the same ballot are for the same value.               *)
(***************************************************************************)
LEMMA PHVVotedOnce ==
  ASSUME MsgInv,
         NEW a1, NEW a2, NEW v1, NEW v2, NEW b,
         VotedForIn(a1, v1, b), VotedForIn(a2, v2, b)
  PROVE  v1 = v2
<1>1. PICK m1 \in sent : m1.type = "2b" /\ m1.val = v1 /\ m1.bal = b /\ m1.acc = a1
  BY Zenon DEF VotedForIn
<1>2. PICK m2 \in sent : m2.type = "2b" /\ m2.val = v2 /\ m2.bal = b /\ m2.acc = a2
  BY Zenon DEF VotedForIn
<1>3. PICK ma1 \in sent : ma1.type = "2a" /\ ma1.bal = b /\ ma1.val = v1
  BY <1>1, Zenon DEF MsgInv
<1>4. PICK ma2 \in sent : ma2.type = "2a" /\ ma2.bal = b /\ ma2.val = v2
  BY <1>2, Zenon DEF MsgInv
<1>5. ma1 = ma2
  BY <1>3, <1>4, PHV2aUnique, Zenon
<1> QED
  BY <1>3, <1>4, <1>5, Zenon

(***************************************************************************)
(* A value voted for in a ballot is safe at that ballot.                   *)
(***************************************************************************)
LEMMA PHVVotedSafe ==
  ASSUME MsgInv, NEW a, NEW v, NEW b, VotedForIn(a, v, b)
  PROVE  SafeAt(v, b)
<1>1. PICK m1 \in sent : m1.type = "2b" /\ m1.val = v /\ m1.bal = b /\ m1.acc = a
  BY Zenon DEF VotedForIn
<1>2. PICK ma \in sent : ma.type = "2a" /\ ma.bal = b /\ ma.val = v
  BY <1>1, Zenon DEF MsgInv
<1> QED
  BY <1>2, Zenon DEF MsgInv

(***************************************************************************)
(* An acceptor that sent a 1b message did not vote in the ballots strictly *)
(* between the reported maxVBal and the ballot of the 1b message.          *)
(***************************************************************************)
LEMMA PHV1bNoVote ==
  ASSUME TypeOK, MsgInv, NEW m \in sent, m.type = "1b",
         NEW bb \in Int, m.maxVBal < bb, bb < m.bal
  PROVE  /\ \A vv \in Values : ~VotedForIn(m.acc, vv, bb)
         /\ WontVoteIn(m.acc, bb)
<1>1. m.bal \in Nat /\ m.maxVBal \in Nat \cup {-1}
  BY PHVMsgType, Zenon
<1>2. bb \in m.maxVBal+1..m.bal-1
  BY <1>1, SMTT("r20")
<1>3. \A vv \in Values : ~VotedForIn(m.acc, vv, bb)
  BY <1>2, Zenon DEF MsgInv
<1>4. \E m2 \in sent : m2.type \in {"1b", "2b"} /\ m2.acc = m.acc /\ m2.bal > bb
  BY <1>1, SMTT("r20")
<1> QED
  BY <1>3, <1>4, Zenon DEF WontVoteIn

(***************************************************************************)
(* Stability of votes, WontVoteIn and SafeAt.                              *)
(***************************************************************************)
LEMMA PHVNoVoteChange ==
  ASSUME NEW mn, sent' = sent \cup {mn}, mn.type # "2b"
  PROVE  \A aa, vv, bb : VotedForIn(aa, vv, bb)' <=> VotedForIn(aa, vv, bb)
BY Zenon DEF VotedForIn

LEMMA PHVWontVoteMono ==
  ASSUME NEW mn, sent' = sent \cup {mn},
         \A aa, vv, bb : VotedForIn(aa, vv, bb)' <=> VotedForIn(aa, vv, bb)
  PROVE  \A aa, bb : WontVoteIn(aa, bb) => WontVoteIn(aa, bb)'
BY Zenon DEF WontVoteIn

LEMMA PHVSafeAtMono ==
  ASSUME \A aa, vv, bb : VotedForIn(aa, vv, bb) => VotedForIn(aa, vv, bb)',
         \A aa, bb : WontVoteIn(aa, bb) => WontVoteIn(aa, bb)'
  PROVE  \A vv, bb : SafeAt(vv, bb) => SafeAt(vv, bb)'
BY Zenon DEF SafeAt

(***************************************************************************)
(* Preservation of the old messages' invariants when the new message is    *)
(* neither a 2a nor a 2b message.                                          *)
(***************************************************************************)
LEMMA PHVOldMsgs ==
  ASSUME MsgInv, NEW mn, sent' = sent \cup {mn},
         mn.type # "2a", mn.type # "2b"
  PROVE  \A m \in sent : PHVMsgOK(m)'
<1>1. \A aa, vv, bb : VotedForIn(aa, vv, bb)' <=> VotedForIn(aa, vv, bb)
  BY PHVNoVoteChange, Zenon
<1>2. \A aa, bb : WontVoteIn(aa, bb) => WontVoteIn(aa, bb)'
  BY <1>1, PHVWontVoteMono, Zenon
<1>3. \A vv, bb : SafeAt(vv, bb) => SafeAt(vv, bb)'
  BY <1>1, <1>2, PHVSafeAtMono, Zenon
<1> SUFFICES ASSUME NEW m \in sent PROVE PHVMsgOK(m)'
  BY Zenon
<1>4. PHVMsgOK(m)
  BY PHVMsgInvEquiv, Zenon
<1> QED
  BY <1>1, <1>3, <1>4, Zenon DEF PHVMsgOK

(***************************************************************************)
(* The individual actions.                                                 *)
(***************************************************************************)
LEMMA PHVPhase1a ==
  ASSUME TypeOK, MsgInv, NEW b \in Ballots, Phase1a(b)
  PROVE  TypeOK' /\ MsgInv'
<1> DEFINE mn == [type |-> "1a", bal |-> b]
<1>1. sent' = sent \cup {mn}
  BY Zenon DEF Phase1a, Send
<1>2. mn \in Messages
  BY SMTT("r20") DEF Messages
<1>3. TypeOK'
  BY <1>1, <1>2, Zenon DEF TypeOK
<1>4. \A m \in sent : PHVMsgOK(m)'
  BY <1>1, PHVOldMsgs, SMTT("r20")
<1>5. PHVMsgOK(mn)'
  BY Zenon DEF PHVMsgOK
<1>6. MsgInv'
  BY <1>1, <1>4, <1>5, PHVMsgInvEquivPrimed, Zenon
<1> QED
  BY <1>3, <1>6, Zenon

LEMMA PHVPhase1b ==
  ASSUME TypeOK, MsgInv, NEW a \in Acceptors, Phase1b(a)
  PROVE  TypeOK' /\ MsgInv'
<1>1. PICK m \in sent, r \in last_voted(a) :
          /\ m.type = "1a"
          /\ \A m2 \in sent: m2.type \in {"1b", "2b"} /\ m2.acc = a => m.bal > m2.bal
          /\ Send([type |-> "1b", bal |-> m.bal,
                   maxVBal |-> r.bal, maxVal |-> r.val, acc |-> a])
  BY Zenon DEF Phase1b
<1> DEFINE mn == [type |-> "1b", bal |-> m.bal,
                  maxVBal |-> r.bal, maxVal |-> r.val, acc |-> a]
<1>2. sent' = sent \cup {mn}
  BY <1>1, Zenon DEF Send
<1>3. m.bal \in Nat
  BY PHVMsgType, Zenon
<1>4. /\ r.bal \in Nat \cup {-1}
      /\ r.val \in Values \cup {None}
      /\ r.bal # -1 => VotedForIn(a, r.val, r.bal)
      /\ \A bb \in Int : bb > r.bal => \A vv : ~VotedForIn(a, vv, bb)
  <2> DEFINE twobs == {m2 \in sent : m2.type = "2b" /\ m2.acc = a}
  <2>1. CASE twobs # {}
    <3>1. r \in twobs /\ \A m2 \in twobs : r.bal >= m2.bal
      BY <2>1, Zenon DEF last_voted
    <3>2. r \in sent /\ r.type = "2b" /\ r.acc = a
      BY <3>1, Zenon
    <3>3. r.bal \in Nat /\ r.val \in Values
      BY <3>2, PHVMsgType, Zenon
    <3>4. VotedForIn(a, r.val, r.bal)
      BY <3>2, Zenon DEF VotedForIn
    <3>5. \A bb \in Int : bb > r.bal => \A vv : ~VotedForIn(a, vv, bb)
      <4> SUFFICES ASSUME NEW bb \in Int, bb > r.bal, NEW vv, VotedForIn(a, vv, bb)
                   PROVE  FALSE
        BY Zenon
      <4>1. PICK m2 \in sent : m2.type = "2b" /\ m2.val = vv /\ m2.bal = bb /\ m2.acc = a
        BY Zenon DEF VotedForIn
      <4>2. r.bal >= bb
        BY <3>1, <4>1, Zenon
      <4> QED
        BY <3>3, <4>2, SMTT("r20")
    <3> QED
      BY <3>3, <3>4, <3>5, Zenon
  <2>2. CASE twobs = {}
    <3>1. r = [bal |-> -1, val |-> None]
      BY <2>2, Zenon DEF last_voted
    <3>2. \A bb, vv : ~VotedForIn(a, vv, bb)
      BY <2>2, Zenon DEF VotedForIn
    <3> QED
      BY <3>1, <3>2, Zenon
  <2> QED
    BY <2>1, <2>2, Zenon
<1>5. mn \in Messages
  BY <1>3, <1>4, SMTT("r20") DEF Messages, Ballots
<1>6. TypeOK'
  BY <1>2, <1>5, Zenon DEF TypeOK
<1>7. \A m2 \in sent : PHVMsgOK(m2)'
  BY <1>2, PHVOldMsgs, SMTT("r20")
<1>8. \A aa, vv, bb : VotedForIn(aa, vv, bb)' <=> VotedForIn(aa, vv, bb)
  BY <1>2, PHVNoVoteChange, SMTT("r20")
<1>9. PHVMsgOK(mn)'
  <2>1. VotedForIn(a, r.val, r.bal)' \/ r.bal = -1
    BY <1>4, <1>8, Zenon
  <2>2. \A bb \in r.bal+1..m.bal-1 : ~\E vv \in Values : VotedForIn(a, vv, bb)'
    <3> SUFFICES ASSUME NEW bb \in r.bal+1..m.bal-1, NEW vv \in Values,
                        VotedForIn(a, vv, bb)'
                 PROVE  FALSE
      BY Zenon
    <3>1. bb \in Int /\ bb > r.bal
      BY <1>3, <1>4, SMTT("r20")
    <3> QED
      BY <3>1, <1>4, <1>8, Zenon
  <2> QED
    BY <2>1, <2>2, Zenon DEF PHVMsgOK
<1>10. MsgInv'
  BY <1>2, <1>7, <1>9, PHVMsgInvEquivPrimed, Zenon
<1> QED
  BY <1>6, <1>10, Zenon

(***************************************************************************)
(* The heart of the proof: the value proposed in Phase2a is safe.          *)
(***************************************************************************)
LEMMA PHVPhase2aSafe ==
  ASSUME TypeOK, MsgInv, NEW b \in Ballots, NEW v \in Values, NEW Q \in Quorums,
         NEW S \in SUBSET {m \in sent : m.type = "1b" /\ m.bal = b},
         \A a \in Q : \E m \in S : m.acc = a,
         \/ \A m \in S : m.maxVBal = -1
         \/ \E c \in 0..(b-1) :
               /\ \A m \in S : m.maxVBal =< c
               /\ \E m \in S : /\ m.maxVBal = c
                               /\ m.maxVal = v
  PROVE  SafeAt(v, b)
<1> SUFFICES ASSUME NEW b2 \in 0..(b-1)
             PROVE  \E QQ \in Quorums : \A a \in QQ : VotedForIn(a, v, b2) \/ WontVoteIn(a, b2)
  BY Zenon DEF SafeAt
<1>0. /\ b \in Nat
      /\ b2 \in Int
      /\ \A m \in S : /\ m \in sent
                      /\ m.type = "1b"
                      /\ m.bal = b
                      /\ m.maxVBal \in Nat \cup {-1}
  <2>1. b \in Nat /\ b2 \in Int
    BY SMTT("r20") DEF Ballots
  <2>2. \A m \in S : m \in sent /\ m.type = "1b" /\ m.bal = b
    BY Zenon
  <2>3. \A m \in S : m.maxVBal \in Nat \cup {-1}
    BY <2>2, PHVMsgType, Zenon
  <2> QED
    BY <2>1, <2>2, <2>3, Zenon
<1>1. CASE \A m \in S : m.maxVBal = -1
  <2> SUFFICES ASSUME NEW a \in Q PROVE WontVoteIn(a, b2)
    BY Zenon
  <2>1. PICK m \in S : m.acc = a
    BY Zenon
  <2>2. m.maxVBal < b2 /\ b2 < m.bal
    BY <1>1, <1>0, <2>1, SMTT("r20")
  <2> QED
    BY <1>0, <2>1, <2>2, PHV1bNoVote, Zenon
<1>2. CASE \E c \in 0..(b-1) :
               /\ \A m \in S : m.maxVBal =< c
               /\ \E m \in S : /\ m.maxVBal = c
                               /\ m.maxVal = v
  <2>1. PICK c \in 0..(b-1) : /\ \A m \in S : m.maxVBal =< c
                              /\ \E m \in S : m.maxVBal = c /\ m.maxVal = v
    BY <1>2, Zenon
  <2>2. PICK m0 \in S : m0.maxVBal = c /\ m0.maxVal = v
    BY <2>1, Zenon
  <2>3. VotedForIn(m0.acc, v, c)
    <3>1. VotedForIn(m0.acc, m0.maxVal, m0.maxVBal) \/ m0.maxVBal = -1
      BY <1>0, Zenon DEF MsgInv
    <3>2. c # -1
      BY SMTT("r20")
    <3> QED
      BY <2>2, <3>1, <3>2, Zenon
  <2>4. SafeAt(v, c)
    BY <2>3, PHVVotedSafe, Zenon
  <2>5. CASE b2 < c
    <3>1. b2 \in 0..(c-1)
      BY <2>5, SMTT("r20")
    <3> QED
      BY <2>4, <3>1, Zenon DEF SafeAt
  <2>6. CASE b2 = c
    <3> SUFFICES ASSUME NEW a \in Q PROVE VotedForIn(a, v, c) \/ WontVoteIn(a, c)
      BY <2>6, Zenon
    <3>1. PICK m \in S : m.acc = a
      BY Zenon
    <3>2. CASE m.maxVBal = c
      <4>1. VotedForIn(a, m.maxVal, m.maxVBal) \/ m.maxVBal = -1
        BY <1>0, <3>1, Zenon DEF MsgInv
      <4>2. VotedForIn(a, m.maxVal, c)
        BY <4>1, <3>2, SMTT("r20")
      <4>3. m.maxVal = v
        BY <4>2, <2>3, PHVVotedOnce, Zenon
      <4> QED
        BY <4>2, <4>3, Zenon
    <3>3. CASE m.maxVBal # c
      <4>1. m.maxVBal < c /\ c < m.bal
        BY <1>0, <2>1, <3>3, SMTT("r20")
      <4>2. c \in Int
        BY SMTT("r20")
      <4> QED
        BY <1>0, <3>1, <4>1, <4>2, PHV1bNoVote, Zenon
    <3> QED
      BY <3>2, <3>3, Zenon
  <2>7. CASE b2 > c
    <3> SUFFICES ASSUME NEW a \in Q PROVE WontVoteIn(a, b2)
      BY Zenon
    <3>1. PICK m \in S : m.acc = a
      BY Zenon
    <3>2. m.maxVBal < b2 /\ b2 < m.bal
      BY <1>0, <2>1, <2>7, SMTT("r20")
    <3> QED
      BY <1>0, <3>1, <3>2, PHV1bNoVote, Zenon
  <2> QED
    BY <1>0, <2>5, <2>6, <2>7, SMTT("r20")
<1> QED
  BY <1>1, <1>2, Zenon

LEMMA PHVPhase2a ==
  ASSUME TypeOK, MsgInv, NEW b \in Ballots, Phase2a(b)
  PROVE  TypeOK' /\ MsgInv'
<1>1. ~ \E m \in sent : (m.type = "2a") /\ (m.bal = b)
  BY Zenon DEF Phase2a
<1>2. PICK v \in Values, Q \in Quorums,
           S \in SUBSET {m \in sent : m.type = "1b" /\ m.bal = b} :
       /\ \A a \in Q : \E m \in S : m.acc = a
       /\ \/ \A m \in S : m.maxVBal = -1
          \/ \E c \in 0..(b-1) :
               /\ \A m \in S : m.maxVBal =< c
               /\ \E m \in S : /\ m.maxVBal = c
                               /\ m.maxVal = v
       /\ Send([type |-> "2a", bal |-> b, val |-> v])
  BY Zenon DEF Phase2a
<1> DEFINE mn == [type |-> "2a", bal |-> b, val |-> v]
<1>3. sent' = sent \cup {mn}
  BY <1>2, Zenon DEF Send
<1>4. mn \in Messages
  BY SMTT("r20") DEF Messages
<1>5. TypeOK'
  BY <1>3, <1>4, Zenon DEF TypeOK
<1>6. \A aa, vv, bb : VotedForIn(aa, vv, bb)' <=> VotedForIn(aa, vv, bb)
  BY <1>3, PHVNoVoteChange, SMTT("r20")
<1>7. \A vv, bb : SafeAt(vv, bb) => SafeAt(vv, bb)'
  BY <1>3, <1>6, PHVWontVoteMono, PHVSafeAtMono, Zenon
<1>8. SafeAt(v, b)
  <2>1. \A a \in Q : \E m \in S : m.acc = a
    BY <1>2, Zenon
  <2>2. \/ \A m \in S : m.maxVBal = -1
        \/ \E c \in 0..(b-1) :
               /\ \A m \in S : m.maxVBal =< c
               /\ \E m \in S : /\ m.maxVBal = c
                               /\ m.maxVal = v
    BY <1>2, Zenon
  <2> QED
    BY <2>1, <2>2, PHVPhase2aSafe, SMTT("r20")
<1>9. PHVMsgOK(mn)'
  <2>1. SafeAt(v, b)'
    BY <1>7, <1>8, Zenon
  <2>2. \A m2 \in sent' : (m2.type = "2a" /\ m2.bal = b) => m2 = mn
    BY <1>1, <1>3, Zenon
  <2> QED
    BY <2>1, <2>2, Zenon DEF PHVMsgOK
<1>10. \A m \in sent : PHVMsgOK(m)'
  <2> SUFFICES ASSUME NEW m \in sent PROVE PHVMsgOK(m)'
    BY Zenon
  <2>1. PHVMsgOK(m)
    BY PHVMsgInvEquiv, Zenon
  <2>2. m.type = "1b" =>
           /\ VotedForIn(m.acc, m.maxVal, m.maxVBal)' \/ m.maxVBal = -1
           /\ \A bb \in m.maxVBal+1..m.bal-1: ~\E vv \in Values: VotedForIn(m.acc, vv, bb)'
    BY <1>6, <2>1, Zenon DEF PHVMsgOK
  <2>3. m.type = "2a" =>
           /\ SafeAt(m.val, m.bal)'
           /\ \A m2 \in sent' : (m2.type = "2a" /\ m2.bal = m.bal) => m2 = m
    <3> SUFFICES ASSUME m.type = "2a"
                 PROVE  /\ SafeAt(m.val, m.bal)'
                        /\ \A m2 \in sent' : (m2.type = "2a" /\ m2.bal = m.bal) => m2 = m
      BY Zenon
    <3>1. SafeAt(m.val, m.bal)'
      BY <1>7, <2>1, Zenon DEF PHVMsgOK
    <3>2. m.bal # b
      BY <1>1, Zenon
    <3>3. \A m2 \in sent : (m2.type = "2a" /\ m2.bal = m.bal) => m2 = m
      BY <2>1, Zenon DEF PHVMsgOK
    <3>4. \A m2 \in sent' : (m2.type = "2a" /\ m2.bal = m.bal) => m2 = m
      BY <1>3, <3>2, <3>3, SMTT("r20")
    <3> QED
      BY <3>1, <3>4, Zenon
  <2>4. m.type = "2b" =>
           \E m2 \in sent' : /\ m2.type = "2a"
                             /\ m2.bal  = m.bal
                             /\ m2.val  = m.val
    BY <1>3, <2>1, Zenon DEF PHVMsgOK
  <2> QED
    BY <2>2, <2>3, <2>4, Zenon DEF PHVMsgOK
<1>11. MsgInv'
  BY <1>3, <1>9, <1>10, PHVMsgInvEquivPrimed, Zenon
<1> QED
  BY <1>5, <1>11, Zenon

LEMMA PHVPhase2b ==
  ASSUME TypeOK, MsgInv, NEW a \in Acceptors, Phase2b(a)
  PROVE  TypeOK' /\ MsgInv'
<1>1. PICK m \in sent :
          /\ m.type = "2a"
          /\ \A m2 \in sent: m2.type \in {"1b", "2b"} /\ m2.acc = a => m.bal >= m2.bal
          /\ Send([type |-> "2b", bal |-> m.bal, val |-> m.val, acc |-> a])
  BY Zenon DEF Phase2b
<1> DEFINE mn == [type |-> "2b", bal |-> m.bal, val |-> m.val, acc |-> a]
<1>2. sent' = sent \cup {mn}
  BY <1>1, Zenon DEF Send
<1>3. m.bal \in Nat /\ m.val \in Values
  BY <1>1, PHVMsgType, Zenon
<1>4. mn \in Messages
  BY <1>3, SMTT("r20") DEF Messages, Ballots
<1>5. TypeOK'
  BY <1>2, <1>4, Zenon DEF TypeOK
<1>6. \A aa, vv, bb : VotedForIn(aa, vv, bb)' <=>
                        (VotedForIn(aa, vv, bb) \/ (aa = a /\ vv = m.val /\ bb = m.bal))
  <2> SUFFICES ASSUME NEW aa, NEW vv, NEW bb
               PROVE  VotedForIn(aa, vv, bb)' <=>
                        (VotedForIn(aa, vv, bb) \/ (aa = a /\ vv = m.val /\ bb = m.bal))
    BY Zenon
  <2>1. mn.type = "2b" /\ mn.val = m.val /\ mn.bal = m.bal /\ mn.acc = a
    BY SMTT("r10")
  <2> QED
    BY <1>2, <2>1, SMTT("r20") DEF VotedForIn
<1>7. \A aa, bb : WontVoteIn(aa, bb) => WontVoteIn(aa, bb)'
  <2> SUFFICES ASSUME NEW aa, NEW bb, WontVoteIn(aa, bb) PROVE WontVoteIn(aa, bb)'
    BY Zenon
  <2>1. PICK m3 \in sent : m3.type \in {"1b", "2b"} /\ m3.acc = aa /\ m3.bal > bb
    BY Zenon DEF WontVoteIn
  <2>2. \A vv \in Values : ~VotedForIn(aa, vv, bb)
    BY Zenon DEF WontVoteIn
  <2>3. aa = a => bb # m.bal
    <3> SUFFICES ASSUME aa = a, bb = m.bal PROVE FALSE
      BY Zenon
    <3>1. m.bal >= m3.bal
      BY <1>1, <2>1, Zenon
    <3>2. m3.bal \in Nat
      BY <2>1, PHVMsgType, Zenon
    <3> QED
      BY <1>3, <2>1, <3>1, <3>2, SMTT("r20")
  <2>4. \A vv \in Values : ~VotedForIn(aa, vv, bb)'
    BY <1>6, <2>2, <2>3, Zenon
  <2>5. \E m4 \in sent' : m4.type \in {"1b", "2b"} /\ m4.acc = aa /\ m4.bal > bb
    BY <1>2, <2>1, Zenon
  <2> QED
    BY <2>4, <2>5, Zenon DEF WontVoteIn
<1>8. \A vv, bb : SafeAt(vv, bb) => SafeAt(vv, bb)'
  <2>1. \A aa, vv, bb : VotedForIn(aa, vv, bb) => VotedForIn(aa, vv, bb)'
    BY <1>6, Zenon
  <2> QED
    BY <1>7, <2>1, PHVSafeAtMono, Zenon
<1>9. PHVMsgOK(mn)'
  <2>1. \E m2 \in sent' : m2.type = "2a" /\ m2.bal = m.bal /\ m2.val = m.val
    BY <1>1, <1>2, Zenon
  <2> QED
    BY <2>1, Zenon DEF PHVMsgOK
<1>10. \A m1 \in sent : PHVMsgOK(m1)'
  <2> SUFFICES ASSUME NEW m1 \in sent PROVE PHVMsgOK(m1)'
    BY Zenon
  <2>1. PHVMsgOK(m1)
    BY PHVMsgInvEquiv, Zenon
  <2>2. m1.type = "1b" =>
           /\ VotedForIn(m1.acc, m1.maxVal, m1.maxVBal)' \/ m1.maxVBal = -1
           /\ \A bb \in m1.maxVBal+1..m1.bal-1: ~\E vv \in Values: VotedForIn(m1.acc, vv, bb)'
    <3> SUFFICES ASSUME m1.type = "1b"
                 PROVE  /\ VotedForIn(m1.acc, m1.maxVal, m1.maxVBal)' \/ m1.maxVBal = -1
                        /\ \A bb \in m1.maxVBal+1..m1.bal-1: ~\E vv \in Values: VotedForIn(m1.acc, vv, bb)'
      BY Zenon
    <3>1. VotedForIn(m1.acc, m1.maxVal, m1.maxVBal)' \/ m1.maxVBal = -1
      BY <1>6, <2>1, Zenon DEF PHVMsgOK
    <3>2. \A bb \in m1.maxVBal+1..m1.bal-1: ~\E vv \in Values: VotedForIn(m1.acc, vv, bb)'
      <4> SUFFICES ASSUME NEW bb \in m1.maxVBal+1..m1.bal-1, NEW vv \in Values,
                          VotedForIn(m1.acc, vv, bb)'
                   PROVE  FALSE
        BY Zenon
      <4>1. ~VotedForIn(m1.acc, vv, bb)
        BY <2>1, Zenon DEF PHVMsgOK
      <4>2. m1.acc = a /\ bb = m.bal
        BY <1>6, <4>1, Zenon
      <4>3. m.bal >= m1.bal
        BY <1>1, <4>2, Zenon
      <4>4. m1.bal \in Nat /\ m1.maxVBal \in Nat \cup {-1}
        BY PHVMsgType, Zenon
      <4> QED
        BY <1>3, <4>2, <4>3, <4>4, SMTT("r20")
    <3> QED
      BY <3>1, <3>2, Zenon
  <2>3. m1.type = "2a" =>
           /\ SafeAt(m1.val, m1.bal)'
           /\ \A m2 \in sent' : (m2.type = "2a" /\ m2.bal = m1.bal) => m2 = m1
    <3> SUFFICES ASSUME m1.type = "2a"
                 PROVE  /\ SafeAt(m1.val, m1.bal)'
                        /\ \A m2 \in sent' : (m2.type = "2a" /\ m2.bal = m1.bal) => m2 = m1
      BY Zenon
    <3>1. SafeAt(m1.val, m1.bal)'
      BY <1>8, <2>1, Zenon DEF PHVMsgOK
    <3>2. \A m2 \in sent : (m2.type = "2a" /\ m2.bal = m1.bal) => m2 = m1
      BY <2>1, Zenon DEF PHVMsgOK
    <3>3. \A m2 \in sent' : (m2.type = "2a" /\ m2.bal = m1.bal) => m2 = m1
      BY <1>2, <3>2, SMTT("r20")
    <3> QED
      BY <3>1, <3>3, Zenon
  <2>4. m1.type = "2b" =>
           \E m2 \in sent' : /\ m2.type = "2a"
                             /\ m2.bal  = m1.bal
                             /\ m2.val  = m1.val
    BY <1>2, <2>1, Zenon DEF PHVMsgOK
  <2> QED
    BY <2>2, <2>3, <2>4, Zenon DEF PHVMsgOK
<1>11. MsgInv'
  BY <1>2, <1>9, <1>10, PHVMsgInvEquivPrimed, Zenon
<1> QED
  BY <1>5, <1>11, Zenon

(***************************************************************************)
(* Two chosen values, ordered by ballot, are equal.                        *)
(***************************************************************************)
LEMMA PHVChosenOrdered ==
  ASSUME Inv, NEW v1 \in Values, NEW v2 \in Values,
         NEW b1 \in Ballots, NEW b2 \in Ballots,
         b1 =< b2, ChosenIn(v1, b1), ChosenIn(v2, b2)
  PROVE  v1 = v2
<1>1. PICK Q1 \in Quorums : \A a \in Q1 : VotedForIn(a, v1, b1)
  BY Zenon DEF ChosenIn
<1>2. PICK Q2 \in Quorums : \A a \in Q2 : VotedForIn(a, v2, b2)
  BY Zenon DEF ChosenIn
<1>3. MsgInv
  BY Zenon DEF Inv
<1>4. CASE b1 = b2
  <2>1. PICK a \in Q1 : a \in Q2
    BY QuorumAssumption, Zenon
  <2> QED
    BY <2>1, <1>1, <1>2, <1>3, <1>4, PHVVotedOnce, Zenon
<1>5. CASE b1 # b2
  <2>1. PICK a2 \in Q2 : TRUE
    BY QuorumAssumption, Zenon
  <2>2. SafeAt(v2, b2)
    BY <2>1, <1>2, <1>3, PHVVotedSafe, Zenon
  <2>3. b1 \in 0..(b2-1)
    BY <1>5, SMTT("r20") DEF Ballots
  <2>4. PICK Q3 \in Quorums : \A a \in Q3 : VotedForIn(a, v2, b1) \/ WontVoteIn(a, b1)
    BY <2>2, <2>3, Zenon DEF SafeAt
  <2>5. PICK a \in Q1 : a \in Q3
    BY QuorumAssumption, Zenon
  <2>6. VotedForIn(a, v1, b1)
    BY <2>5, <1>1, Zenon
  <2>7. ~WontVoteIn(a, b1)
    BY <2>6, Zenon DEF WontVoteIn
  <2>8. VotedForIn(a, v2, b1)
    BY <2>4, <2>5, <2>7, Zenon
  <2> QED
    BY <2>6, <2>8, <1>3, PHVVotedOnce, Zenon
<1> QED
  BY <1>4, <1>5, Zenon

\* END AGENT HELPERS

THEOREM Invariant == Spec => []Inv
\* BEGIN AGENT PROOF Paxos/PaxosHistVar_Invariant.tla
<1>1. Init => Inv
  BY SMTT("r20") DEF Init, Inv, TypeOK, MsgInv
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    BY Zenon
  <2>1. TypeOK /\ MsgInv
    BY Zenon DEF Inv
  <2>2. CASE UNCHANGED vars
    BY <2>1, <2>2, SMTT("r20") DEF vars, Inv, TypeOK, MsgInv, VotedForIn, SafeAt, WontVoteIn
  <2>3. ASSUME NEW b \in Ballots, Phase1a(b) PROVE Inv'
    BY <2>1, <2>3, PHVPhase1a, Zenon DEF Inv
  <2>4. ASSUME NEW b \in Ballots, Phase2a(b) PROVE Inv'
    BY <2>1, <2>4, PHVPhase2a, Zenon DEF Inv
  <2>5. ASSUME NEW a \in Acceptors, Phase1b(a) PROVE Inv'
    BY <2>1, <2>5, PHVPhase1b, Zenon DEF Inv
  <2>6. ASSUME NEW a \in Acceptors, Phase2b(a) PROVE Inv'
    BY <2>1, <2>6, PHVPhase2b, Zenon DEF Inv
  <2> QED
    BY <2>2, <2>3, <2>4, <2>5, <2>6, Zenon DEF Next
<1> QED
  BY <1>1, <1>2, PTL DEF Spec
\* END AGENT PROOF Paxos/PaxosHistVar_Invariant.tla

THEOREM Consistent == Spec => []Consistency
\* BEGIN AGENT PROOF Paxos/PaxosHistVar_Consistent.tla
<1>1. Inv => Consistency
  <2> SUFFICES ASSUME Inv, NEW v1 \in Values, NEW v2 \in Values, Chosen(v1), Chosen(v2)
               PROVE  v1 = v2
    BY Zenon DEF Consistency
  <2>1. PICK b1 \in Ballots : ChosenIn(v1, b1)
    BY Zenon DEF Chosen
  <2>2. PICK b2 \in Ballots : ChosenIn(v2, b2)
    BY Zenon DEF Chosen
  <2>3. CASE b1 =< b2
    BY <2>1, <2>2, <2>3, PHVChosenOrdered, Zenon
  <2>4. CASE b2 =< b1
    BY <2>1, <2>2, <2>4, PHVChosenOrdered, Zenon
  <2> QED
    BY <2>3, <2>4, SMTT("r20") DEF Ballots
<1> QED
  BY <1>1, Invariant, PTL
\* END AGENT PROOF Paxos/PaxosHistVar_Consistent.tla
====
