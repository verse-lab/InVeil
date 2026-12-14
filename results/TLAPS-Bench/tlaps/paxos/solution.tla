---- MODULE Paxos ----
EXTENDS PaxosDefs

\* BEGIN AGENT HELPERS
(***************************************************************************)
(* Type correctness and the inductive invariant of the algorithm.          *)
(***************************************************************************)
PxMessages ==
       [type : {"1a"}, bal : Ballots]
  \cup [type : {"1b"}, acc : Acceptors, bal : Ballots,
        maxVBal : Ballots \cup {-1}, maxVal : Values \cup {None}]
  \cup [type : {"2a"}, bal : Ballots, val : Values]
  \cup [type : {"2b"}, acc : Acceptors, bal : Ballots, val : Values]

PxTypeOK ==
  /\ msgs \in SUBSET PxMessages
  /\ maxVBal \in [Acceptors -> Ballots \cup {-1}]
  /\ maxBal \in [Acceptors -> Ballots \cup {-1}]
  /\ maxVal \in [Acceptors -> Values \cup {None}]
  /\ \A a \in Acceptors : maxBal[a] >= maxVBal[a]

PxWontVoteIn(a, b) == /\ \A v \in Values : ~ VotedForIn(a, v, b)
                      /\ maxBal[a] > b

PxSafeAt(v, b) ==
  \A b2 \in 0..(b-1) :
    \E Q \in Quorums :
      \A a \in Q : VotedForIn(a, v, b2) \/ PxWontVoteIn(a, b2)

Px1bInv(m) ==
  /\ m.bal =< maxBal[m.acc]
  /\ \/ /\ m.maxVal \in Values
        /\ m.maxVBal \in Ballots
        /\ VotedForIn(m.acc, m.maxVal, m.maxVBal)
     \/ /\ m.maxVal = None
        /\ m.maxVBal = -1
  /\ \A b2 \in (m.maxVBal+1)..(m.bal-1) :
        ~ \E v \in Values : VotedForIn(m.acc, v, b2)

Px2aInv(m) ==
  /\ PxSafeAt(m.val, m.bal)
  /\ \A ma \in msgs : (ma.type = "2a") /\ (ma.bal = m.bal) => (ma = m)

Px2bInv(m) ==
  /\ \E ma \in msgs : /\ ma.type = "2a"
                      /\ ma.bal = m.bal
                      /\ ma.val = m.val
  /\ m.bal =< maxVBal[m.acc]

PxMsgInv ==
  \A m \in msgs :
    /\ (m.type = "1b") => Px1bInv(m)
    /\ (m.type = "2a") => Px2aInv(m)
    /\ (m.type = "2b") => Px2bInv(m)

PxAccInv ==
  \A a \in Acceptors :
    /\ (maxVal[a] = None) <=> (maxVBal[a] = -1)
    /\ (maxVBal[a] >= 0) => VotedForIn(a, maxVal[a], maxVBal[a])

PxInv == PxTypeOK /\ PxMsgInv /\ PxAccInv

(***************************************************************************)
(* Monotonicity facts that hold for every step of the specification.       *)
(***************************************************************************)
PxMonoProp ==
  /\ msgs \subseteq msgs'
  /\ \A a \in Acceptors : maxBal[a] =< maxBal'[a]
  /\ \A a \in Acceptors : maxVBal[a] =< maxVBal'[a]
  /\ \A m \in msgs' \ msgs : m.type = "2b" => maxBal[m.acc] =< m.bal
  /\ \A m \in msgs' \ msgs :
        m.type = "2a" => \A m2 \in msgs : m2.type = "2a" => m2.bal # m.bal

LEMMA PxNoneNotValue == None \notin Values
<1>1. {y \in Values : y \notin y} \notin Values
  BY SMTT("r30")
<1>2. \E x : x \notin Values
  BY <1>1, SMTT("r30")
<1>3. QED
  BY <1>2, SMTT("r30") DEF None

LEMMA PxQuorumNonEmpty == \A Q \in Quorums : Q # {}
  BY QuorumAssumption, SMTT("r30")

LEMMA PxVotedInv ==
  ASSUME PxMsgInv, NEW a, NEW v, NEW b, VotedForIn(a, v, b)
  PROVE  PxSafeAt(v, b) /\ b =< maxVBal[a]
<1>1. PICK m \in msgs : m.type = "2b" /\ m.val = v /\ m.bal = b /\ m.acc = a
  BY SMTT("r30") DEF VotedForIn
<1>2. Px2bInv(m)
  BY <1>1, SMTT("r30") DEF PxMsgInv
<1>3. PICK ma \in msgs : ma.type = "2a" /\ ma.bal = b /\ ma.val = v
  BY <1>1, <1>2, SMTT("r30") DEF Px2bInv
<1>4. Px2aInv(ma)
  BY <1>3, SMTT("r30") DEF PxMsgInv
<1>5. QED
  BY <1>1, <1>2, <1>3, <1>4, SMTT("r30") DEF Px2aInv, Px2bInv

LEMMA PxVotedOnce ==
  ASSUME PxMsgInv, NEW a1, NEW a2, NEW b, NEW v1, NEW v2,
         VotedForIn(a1, v1, b), VotedForIn(a2, v2, b)
  PROVE  v1 = v2
<1>1. PICK m1 \in msgs : m1.type = "2b" /\ m1.val = v1 /\ m1.bal = b /\ m1.acc = a1
  BY SMTT("r30") DEF VotedForIn
<1>2. PICK m2 \in msgs : m2.type = "2b" /\ m2.val = v2 /\ m2.bal = b /\ m2.acc = a2
  BY SMTT("r30") DEF VotedForIn
<1>3. PICK ma1 \in msgs : ma1.type = "2a" /\ ma1.bal = b /\ ma1.val = v1
  BY <1>1, SMTT("r30") DEF PxMsgInv, Px2bInv
<1>4. PICK ma2 \in msgs : ma2.type = "2a" /\ ma2.bal = b /\ ma2.val = v2
  BY <1>2, SMTT("r30") DEF PxMsgInv, Px2bInv
<1>5. ma1 = ma2
  BY <1>3, <1>4, SMTT("r30") DEF PxMsgInv, Px2aInv
<1>6. QED
  BY <1>3, <1>4, <1>5, SMTT("r30")

LEMMA PxSafeAtPhase2a ==
  ASSUME PxInv, NEW b \in Ballots, NEW v \in Values, NEW Q \in Quorums,
         NEW S \in SUBSET {m \in msgs : (m.type = "1b") /\ (m.bal = b)},
         \A a \in Q : \E m \in S : m.acc = a,
         \/ \A m \in S : m.maxVBal = -1
         \/ \E c \in 0..(b-1) :
               /\ \A m \in S : m.maxVBal =< c
               /\ \E m \in S : /\ m.maxVBal = c
                               /\ m.maxVal = v
  PROVE  PxSafeAt(v, b)
<1> USE DEF Ballots
<1>0. Q \subseteq Acceptors
  BY QuorumAssumption, SMTT("r30")
<1>1. ASSUME NEW m \in S
      PROVE  /\ m \in msgs
             /\ m.type = "1b"
             /\ m.bal = b
             /\ m.acc \in Acceptors
             /\ m.maxVBal \in Ballots \cup {-1}
             /\ Px1bInv(m)
  BY SMTT("r30") DEF PxInv, PxTypeOK, PxMessages, PxMsgInv
<1>2. ASSUME NEW a \in Q
      PROVE  maxBal[a] \in Int /\ maxBal[a] >= b
  <2>1. PICK m \in S : m.acc = a
    BY <1>2, SMTT("r30")
  <2>2. QED
    BY <1>0, <1>1, <2>1, SMTT("r30") DEF Px1bInv, PxInv, PxTypeOK
<1> SUFFICES ASSUME NEW b2 \in 0..(b-1)
             PROVE  \E QQ \in Quorums :
                       \A a \in QQ : VotedForIn(a, v, b2) \/ PxWontVoteIn(a, b2)
  BY SMTT("r30") DEF PxSafeAt
<1>3. CASE \A m \in S : m.maxVBal = -1
  <2>1. ASSUME NEW a \in Q PROVE PxWontVoteIn(a, b2)
    <3>1. PICK m \in S : m.acc = a
      BY <2>1, SMTT("r30")
    <3>2. \A w \in Values : ~ VotedForIn(a, w, b2)
      BY <1>1, <1>3, <3>1, SMTT("r30") DEF Px1bInv
    <3>3. QED
      BY <1>2, <3>2, SMTT("r30") DEF PxWontVoteIn
  <2>2. QED
    BY <2>1, SMTT("r30")
<1>4. CASE \E c \in 0..(b-1) :
               /\ \A m \in S : m.maxVBal =< c
               /\ \E m \in S : /\ m.maxVBal = c
                               /\ m.maxVal = v
  <2>1. PICK c \in 0..(b-1) :
               /\ \A m \in S : m.maxVBal =< c
               /\ \E m \in S : /\ m.maxVBal = c
                               /\ m.maxVal = v
    BY <1>4, SMTT("r30")
  <2>2. PICK m0 \in S : m0.maxVBal = c /\ m0.maxVal = v
    BY <2>1, SMTT("r30")
  <2>3. VotedForIn(m0.acc, v, c)
    BY <1>1, <2>2, SMTT("r30") DEF Px1bInv
  <2>4. CASE b2 > c
    <3>1. ASSUME NEW a \in Q PROVE PxWontVoteIn(a, b2)
      <4>1. PICK m \in S : m.acc = a
        BY <3>1, SMTT("r30")
      <4>2. \A w \in Values : ~ VotedForIn(a, w, b2)
        BY <1>1, <2>1, <2>4, <4>1, SMTT("r30") DEF Px1bInv
      <4>3. QED
        BY <1>2, <4>2, SMTT("r30") DEF PxWontVoteIn
    <3>2. QED
      BY <3>1, SMTT("r30")
  <2>5. CASE b2 = c
    <3>1. ASSUME NEW a \in Q PROVE VotedForIn(a, v, c) \/ PxWontVoteIn(a, c)
      <4>1. CASE \E w \in Values : VotedForIn(a, w, c)
        BY <4>1, <2>3, PxVotedOnce, SMTT("r30") DEF PxInv
      <4>2. CASE ~ \E w \in Values : VotedForIn(a, w, c)
        BY <4>2, <1>2, <2>1, SMTT("r30") DEF PxWontVoteIn
      <4>3. QED
        BY <4>1, <4>2, SMTT("r30")
    <3>2. QED
      BY <3>1, <2>5, SMTT("r30")
  <2>6. CASE b2 < c
    <3>1. PxSafeAt(v, c)
      BY <2>3, PxVotedInv, SMTT("r30") DEF PxInv
    <3>2. b2 \in 0..(c-1)
      BY <2>1, <2>6, SMTT("r30")
    <3>3. PICK QQ \in Quorums :
                \A a \in QQ : VotedForIn(a, v, b2) \/ PxWontVoteIn(a, b2)
      BY <3>1, <3>2, SMTT("r30") DEF PxSafeAt
    <3>4. QED
      BY <3>3, SMTT("r30")
  <2>7. QED
    BY <2>1, <2>4, <2>5, <2>6, SMTT("r30")
<1>5. QED
  BY <1>3, <1>4, SMTT("r30")

LEMMA PxTypeStep ==
  ASSUME PxTypeOK, [Next]_vars
  PROVE  PxTypeOK'
<1> USE DEF Ballots
<1>1. CASE UNCHANGED vars
  BY <1>1, SMTT("r30") DEF vars, PxTypeOK
<1>2. ASSUME NEW b \in Ballots, Phase1a(b) PROVE PxTypeOK'
  BY <1>2, SMTT("r30") DEF Phase1a, Send, PxTypeOK, PxMessages
<1>3. ASSUME NEW b \in Ballots, Phase2a(b) PROVE PxTypeOK'
  <2>1. PICK v \in Values : Send([type |-> "2a", bal |-> b, val |-> v])
    BY <1>3, SMTT("r30") DEF Phase2a
  <2>2. QED
    BY <1>3, <2>1, SMTT("r30") DEF Phase2a, Send, PxTypeOK, PxMessages
<1>4. ASSUME NEW a \in Acceptors, Phase1b(a) PROVE PxTypeOK'
  <2>1. PICK mm \in msgs : Phase1b(a)!(mm)
    BY <1>4, SMTT("r30") DEF Phase1b
  <2>2. mm.bal \in Nat
    BY <2>1, SMTT("r30") DEF PxTypeOK, PxMessages
  <2>3. QED
    BY <2>1, <2>2, SMTT("r30") DEF Send, PxTypeOK, PxMessages
<1>5. ASSUME NEW a \in Acceptors, Phase2b(a) PROVE PxTypeOK'
  <2>1. PICK mm \in msgs : Phase2b(a)!(mm)
    BY <1>5, SMTT("r30") DEF Phase2b
  <2>2. mm.bal \in Nat /\ mm.val \in Values
    BY <2>1, SMTT("r30") DEF PxTypeOK, PxMessages
  <2>3. QED
    BY <2>1, <2>2, SMTT("r30") DEF Send, PxTypeOK, PxMessages
<1>6. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, SMTT("r30") DEF Next

LEMMA PxMono ==
  ASSUME PxTypeOK, [Next]_vars
  PROVE  PxMonoProp
<1> USE DEF Ballots
<1>1. CASE UNCHANGED vars
  BY <1>1, SMTT("r30") DEF vars, PxMonoProp, PxTypeOK
<1>2. ASSUME NEW b \in Ballots, Phase1a(b) PROVE PxMonoProp
  BY <1>2, SMTT("r30") DEF Phase1a, Send, PxMonoProp, PxTypeOK
<1>3. ASSUME NEW b \in Ballots, Phase2a(b) PROVE PxMonoProp
  <2>1. PICK v \in Values : Send([type |-> "2a", bal |-> b, val |-> v])
    BY <1>3, SMTT("r30") DEF Phase2a
  <2>2. QED
    BY <1>3, <2>1, SMTT("r30") DEF Phase2a, Send, PxMonoProp, PxTypeOK
<1>4. ASSUME NEW a \in Acceptors, Phase1b(a) PROVE PxMonoProp
  <2>1. PICK mm \in msgs : Phase1b(a)!(mm)
    BY <1>4, SMTT("r30") DEF Phase1b
  <2>2. mm.bal \in Nat
    BY <2>1, SMTT("r30") DEF PxTypeOK, PxMessages
  <2>3. QED
    BY <2>1, <2>2, SMTT("r30") DEF Send, PxMonoProp, PxTypeOK
<1>5. ASSUME NEW a \in Acceptors, Phase2b(a) PROVE PxMonoProp
  <2>1. PICK mm \in msgs : Phase2b(a)!(mm)
    BY <1>5, SMTT("r30") DEF Phase2b
  <2>2. mm.bal \in Nat
    BY <2>1, SMTT("r30") DEF PxTypeOK, PxMessages
  <2>3. QED
    BY <2>1, <2>2, SMTT("r30") DEF Send, PxMonoProp, PxTypeOK
<1>6. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, SMTT("r30") DEF Next

LEMMA PxWontVoteStable ==
  ASSUME PxTypeOK, PxTypeOK', PxMonoProp,
         NEW a \in Acceptors, NEW b \in Int, PxWontVoteIn(a, b)
  PROVE  PxWontVoteIn(a, b)'
<1>1. maxBal'[a] > b
  BY SMTT("r30") DEF PxMonoProp, PxTypeOK, PxWontVoteIn, Ballots
<1>2. ASSUME NEW v \in Values, VotedForIn(a, v, b)' PROVE FALSE
  <2>1. PICK m \in msgs' : m.type = "2b" /\ m.val = v /\ m.bal = b /\ m.acc = a
    BY <1>2, SMTT("r30") DEF VotedForIn
  <2>2. CASE m \in msgs
    BY <2>1, <2>2, SMTT("r30") DEF PxWontVoteIn, VotedForIn
  <2>3. CASE m \notin msgs
    BY <2>1, <2>3, SMTT("r30") DEF PxMonoProp, PxWontVoteIn, PxTypeOK, Ballots
  <2>4. QED
    BY <2>2, <2>3, SMTT("r30")
<1>3. QED
  BY <1>1, <1>2, SMTT("r30") DEF PxWontVoteIn

LEMMA PxSafeAtStable ==
  ASSUME PxTypeOK, PxTypeOK', PxMonoProp,
         NEW v, NEW b \in Int, PxSafeAt(v, b)
  PROVE  PxSafeAt(v, b)'
<1> SUFFICES ASSUME NEW b2 \in 0..(b-1)
             PROVE  \E Q \in Quorums :
                       \A a \in Q : VotedForIn(a, v, b2)' \/ PxWontVoteIn(a, b2)'
  BY SMTT("r30") DEF PxSafeAt
<1>1. PICK Q \in Quorums : \A a \in Q : VotedForIn(a, v, b2) \/ PxWontVoteIn(a, b2)
  BY SMTT("r30") DEF PxSafeAt
<1>2. ASSUME NEW a \in Q PROVE VotedForIn(a, v, b2)' \/ PxWontVoteIn(a, b2)'
  <2>1. a \in Acceptors
    BY QuorumAssumption, SMTT("r30")
  <2>2. CASE VotedForIn(a, v, b2)
    BY <2>2, SMTT("r30") DEF PxMonoProp, VotedForIn
  <2>3. CASE PxWontVoteIn(a, b2)
    BY <2>1, <2>3, PxWontVoteStable, SMTT("r30")
  <2>4. QED
    BY <1>1, <2>2, <2>3, SMTT("r30")
<1>3. QED
  BY <1>1, <1>2, SMTT("r30")

LEMMA PxOldMsg ==
  ASSUME PxInv, PxTypeOK', PxMonoProp, NEW m \in msgs
  PROVE  /\ (m.type = "1b") => Px1bInv(m)'
         /\ (m.type = "2a") => Px2aInv(m)'
         /\ (m.type = "2b") => Px2bInv(m)'
<1> USE DEF Ballots
<1>1. ASSUME m.type = "1b" PROVE Px1bInv(m)'
  <2>1. m \in [type : {"1b"}, acc : Acceptors, bal : Ballots,
               maxVBal : Ballots \cup {-1}, maxVal : Values \cup {None}]
    BY <1>1, SMTT("r30") DEF PxInv, PxTypeOK, PxMessages
  <2>2. Px1bInv(m)
    BY <1>1, SMTT("r30") DEF PxInv, PxMsgInv
  <2>3. m.bal =< maxBal'[m.acc]
    BY <2>1, <2>2, SMTT("r30") DEF Px1bInv, PxInv, PxTypeOK, PxMonoProp
  <2>4. \/ /\ m.maxVal \in Values
           /\ m.maxVBal \in Ballots
           /\ VotedForIn(m.acc, m.maxVal, m.maxVBal)'
        \/ /\ m.maxVal = None
           /\ m.maxVBal = -1
    BY <2>2, SMTT("r30") DEF Px1bInv, PxMonoProp, VotedForIn
  <2>5. ASSUME NEW b2 \in (m.maxVBal+1)..(m.bal-1), NEW v \in Values,
               VotedForIn(m.acc, v, b2)'
        PROVE  FALSE
    <3>1. PICK m2 \in msgs' : m2.type = "2b" /\ m2.val = v /\ m2.bal = b2 /\ m2.acc = m.acc
      BY <2>5, SMTT("r30") DEF VotedForIn
    <3>2. CASE m2 \in msgs
      BY <2>2, <3>1, <3>2, SMTT("r30") DEF Px1bInv, VotedForIn
    <3>3. CASE m2 \notin msgs
      <4>1. maxBal[m.acc] =< b2
        BY <3>1, <3>3, SMTT("r30") DEF PxMonoProp
      <4>2. QED
        BY <2>1, <2>2, <4>1, SMTT("r30") DEF Px1bInv, PxInv, PxTypeOK
    <3>4. QED
      BY <3>2, <3>3, SMTT("r30")
  <2>6. QED
    BY <2>3, <2>4, <2>5, SMTT("r30") DEF Px1bInv
<1>2. ASSUME m.type = "2a" PROVE Px2aInv(m)'
  <2>1. m \in [type : {"2a"}, bal : Ballots, val : Values]
    BY <1>2, SMTT("r30") DEF PxInv, PxTypeOK, PxMessages
  <2>2. Px2aInv(m)
    BY <1>2, SMTT("r30") DEF PxInv, PxMsgInv
  <2>3. PxSafeAt(m.val, m.bal)'
    BY <2>1, <2>2, PxSafeAtStable, SMTT("r30") DEF Px2aInv, PxInv
  <2>4. ASSUME NEW ma \in msgs', ma.type = "2a", ma.bal = m.bal PROVE ma = m
    <3>1. CASE ma \in msgs
      BY <2>2, <2>4, <3>1, SMTT("r30") DEF Px2aInv
    <3>2. CASE ma \notin msgs
      BY <1>2, <2>4, <3>2, SMTT("r30") DEF PxMonoProp
    <3>3. QED
      BY <3>1, <3>2, SMTT("r30")
  <2>5. QED
    BY <2>3, <2>4, SMTT("r30") DEF Px2aInv
<1>3. ASSUME m.type = "2b" PROVE Px2bInv(m)'
  <2>1. m \in [type : {"2b"}, acc : Acceptors, bal : Ballots, val : Values]
    BY <1>3, SMTT("r30") DEF PxInv, PxTypeOK, PxMessages
  <2>2. Px2bInv(m)
    BY <1>3, SMTT("r30") DEF PxInv, PxMsgInv
  <2>3. QED
    BY <2>1, <2>2, SMTT("r30") DEF Px2bInv, PxMonoProp, PxInv, PxTypeOK
<1>4. QED
  BY <1>1, <1>2, <1>3, SMTT("r30")

LEMMA PxMsgStep ==
  ASSUME PxInv, [Next]_vars
  PROVE  PxMsgInv'
<1> USE DEF Ballots
<1>1. PxTypeOK'
  BY PxTypeStep, SMTT("r30") DEF PxInv
<1>2. PxMonoProp
  BY PxMono, SMTT("r30") DEF PxInv
<1> SUFFICES ASSUME NEW m \in msgs'
             PROVE  /\ (m.type = "1b") => Px1bInv(m)'
                    /\ (m.type = "2a") => Px2aInv(m)'
                    /\ (m.type = "2b") => Px2bInv(m)'
  BY SMTT("r30") DEF PxMsgInv
<1>3. CASE m \in msgs
  BY <1>1, <1>2, <1>3, PxOldMsg, SMTT("r30")
<1>4. CASE m \notin msgs
  <2>1. CASE UNCHANGED vars
    BY <1>4, <2>1, SMTT("r30") DEF vars
  <2>2. ASSUME NEW b \in Ballots, Phase1a(b)
        PROVE  /\ (m.type = "1b") => Px1bInv(m)'
               /\ (m.type = "2a") => Px2aInv(m)'
               /\ (m.type = "2b") => Px2bInv(m)'
    <3>1. m = [type |-> "1a", bal |-> b]
      BY <1>4, <2>2, SMTT("r30") DEF Phase1a, Send
    <3>2. QED
      BY <3>1, SMTT("r30")
  <2>3. ASSUME NEW a \in Acceptors, Phase1b(a)
        PROVE  /\ (m.type = "1b") => Px1bInv(m)'
               /\ (m.type = "2a") => Px2aInv(m)'
               /\ (m.type = "2b") => Px2bInv(m)'
    <3>1. PICK mm \in msgs : Phase1b(a)!(mm)
      BY <2>3, SMTT("r30") DEF Phase1b
    <3>2. m = [type |-> "1b", bal |-> mm.bal, maxVBal |-> maxVBal[a],
               maxVal |-> maxVal[a], acc |-> a]
      BY <1>4, <3>1, SMTT("r30") DEF Send
    <3>3. mm.bal \in Nat
      BY <3>1, SMTT("r30") DEF PxInv, PxTypeOK, PxMessages
    <3>4. m.bal =< maxBal'[m.acc]
      BY <3>1, <3>2, <3>3, SMTT("r30") DEF PxInv, PxTypeOK
    <3>5. \/ /\ m.maxVal \in Values
             /\ m.maxVBal \in Ballots
             /\ VotedForIn(m.acc, m.maxVal, m.maxVBal)'
          \/ /\ m.maxVal = None
             /\ m.maxVBal = -1
      <4>1. CASE maxVBal[a] = -1
        BY <3>2, <4>1, SMTT("r30") DEF PxInv, PxAccInv
      <4>2. CASE maxVBal[a] # -1
        <5>1. maxVBal[a] \in Nat /\ maxVal[a] \in Values
          BY <4>2, PxNoneNotValue, SMTT("r30") DEF PxInv, PxTypeOK, PxAccInv
        <5>2. VotedForIn(a, maxVal[a], maxVBal[a])
          BY <5>1, SMTT("r30") DEF PxInv, PxAccInv
        <5>3. QED
          BY <1>2, <3>2, <5>1, <5>2, SMTT("r30") DEF PxMonoProp, VotedForIn
      <4>3. QED
        BY <4>1, <4>2, SMTT("r30")
    <3>6. ASSUME NEW b2 \in (m.maxVBal+1)..(m.bal-1), NEW v \in Values,
                 VotedForIn(m.acc, v, b2)'
          PROVE  FALSE
      <4>1. VotedForIn(a, v, b2)
        BY <3>1, <3>2, <3>6, SMTT("r30") DEF VotedForIn, Send
      <4>2. b2 =< maxVBal[a]
        BY <4>1, PxVotedInv, SMTT("r30") DEF PxInv
      <4>3. QED
        BY <3>2, <4>2, <3>6, SMTT("r30") DEF PxInv, PxTypeOK
    <3>7. QED
      BY <3>2, <3>4, <3>5, <3>6, SMTT("r30") DEF Px1bInv
  <2>4. ASSUME NEW b \in Ballots, Phase2a(b)
        PROVE  /\ (m.type = "1b") => Px1bInv(m)'
               /\ (m.type = "2a") => Px2aInv(m)'
               /\ (m.type = "2b") => Px2bInv(m)'
    <3>1. PICK v \in Values, Q \in Quorums,
               S \in SUBSET {mx \in msgs : (mx.type = "1b") /\ (mx.bal = b)} :
            /\ \A ac \in Q : \E mx \in S : mx.acc = ac
            /\ \/ \A mx \in S : mx.maxVBal = -1
               \/ \E c \in 0..(b-1) :
                     /\ \A mx \in S : mx.maxVBal =< c
                     /\ \E mx \in S : /\ mx.maxVBal = c
                                      /\ mx.maxVal = v
            /\ Send([type |-> "2a", bal |-> b, val |-> v])
      BY <2>4, SMTT("r30") DEF Phase2a
    <3>2. m = [type |-> "2a", bal |-> b, val |-> v]
      BY <1>4, <3>1, SMTT("r30") DEF Send
    <3>3. PxSafeAt(v, b)
      BY <3>1, PxSafeAtPhase2a, SMTT("r30")
    <3>4. PxSafeAt(v, b)'
      BY <3>3, <1>1, <1>2, PxSafeAtStable, SMTT("r30") DEF PxInv
    <3>5. ASSUME NEW ma \in msgs', ma.type = "2a", ma.bal = b PROVE ma = m
      <4>1. CASE ma \in msgs
        BY <2>4, <3>5, <4>1, SMTT("r30") DEF Phase2a
      <4>2. CASE ma \notin msgs
        BY <3>1, <3>2, <4>2, SMTT("r30") DEF Send
      <4>3. QED
        BY <4>1, <4>2, SMTT("r30")
    <3>6. QED
      BY <3>2, <3>4, <3>5, SMTT("r30") DEF Px2aInv
  <2>5. ASSUME NEW a \in Acceptors, Phase2b(a)
        PROVE  /\ (m.type = "1b") => Px1bInv(m)'
               /\ (m.type = "2a") => Px2aInv(m)'
               /\ (m.type = "2b") => Px2bInv(m)'
    <3>1. PICK mm \in msgs : Phase2b(a)!(mm)
      BY <2>5, SMTT("r30") DEF Phase2b
    <3>2. m = [type |-> "2b", bal |-> mm.bal, val |-> mm.val, acc |-> a]
      BY <1>4, <3>1, SMTT("r30") DEF Send
    <3>3. mm.bal \in Nat
      BY <3>1, SMTT("r30") DEF PxInv, PxTypeOK, PxMessages
    <3>4. QED
      BY <3>1, <3>2, <3>3, <1>1, SMTT("r30") DEF Px2bInv, PxInv, PxTypeOK, Send
  <2>6. QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5, SMTT("r30") DEF Next
<1>5. QED
  BY <1>3, <1>4, SMTT("r30")

LEMMA PxAccStep ==
  ASSUME PxInv, [Next]_vars
  PROVE  PxAccInv'
<1> USE DEF Ballots
<1>1. PxMonoProp
  BY PxMono, SMTT("r30") DEF PxInv
<1>2. CASE maxVBal' = maxVBal /\ maxVal' = maxVal
  BY <1>1, <1>2, SMTT("r30") DEF PxInv, PxAccInv, PxMonoProp, VotedForIn
<1>3. ASSUME NEW a \in Acceptors, Phase2b(a) PROVE PxAccInv'
  <2>1. PICK mm \in msgs : Phase2b(a)!(mm)
    BY <1>3, SMTT("r30") DEF Phase2b
  <2>2. mm.bal \in Nat /\ mm.val \in Values
    BY <2>1, SMTT("r30") DEF PxInv, PxTypeOK, PxMessages
  <2>3. None \notin Values
    BY PxNoneNotValue, SMTT("r30")
  <2>4. QED
    BY <1>1, <2>1, <2>2, <2>3, SMTT("r30") DEF PxInv, PxTypeOK, PxAccInv, PxMonoProp, VotedForIn, Send
<1>4. QED
  BY <1>2, <1>3, SMTT("r30") DEF Next, vars, Phase1a, Phase1b, Phase2a

LEMMA PxInvInit == Init => PxInv
<1> SUFFICES ASSUME Init PROVE PxInv
  BY SMTT("r30")
<1>1. PxTypeOK
  BY SMTT("r30") DEF Init, PxTypeOK, PxMessages, Ballots
<1>2. PxMsgInv
  BY SMTT("r30") DEF Init, PxMsgInv
<1>3. PxAccInv
  BY SMTT("r30") DEF Init, PxAccInv, VotedForIn
<1>4. QED
  BY <1>1, <1>2, <1>3, SMTT("r30") DEF PxInv

LEMMA PxInvStep == PxInv /\ [Next]_vars => PxInv'
<1> SUFFICES ASSUME PxInv, [Next]_vars PROVE PxInv'
  BY SMTT("r30")
<1>1. PxTypeOK'
  BY PxTypeStep, SMTT("r30") DEF PxInv
<1>2. PxMsgInv'
  BY PxMsgStep, SMTT("r30")
<1>3. PxAccInv'
  BY PxAccStep, SMTT("r30")
<1>4. QED
  BY <1>1, <1>2, <1>3, SMTT("r30") DEF PxInv

THEOREM PxInvariant == Spec => []PxInv
  BY PxInvInit, PxInvStep, PTL DEF Spec

LEMMA PxChosenAgree ==
  ASSUME PxInv, NEW v1 \in Values, NEW v2 \in Values,
         NEW b1 \in Ballots, NEW b2 \in Ballots,
         ChosenIn(v1, b1), ChosenIn(v2, b2), b1 =< b2
  PROVE  v1 = v2
<1> USE DEF Ballots
<1>1. CASE b1 = b2
  <2>1. PICK Q1 \in Quorums : \A a \in Q1 : VotedForIn(a, v1, b1)
    BY SMTT("r30") DEF ChosenIn
  <2>2. PICK Q2 \in Quorums : \A a \in Q2 : VotedForIn(a, v2, b2)
    BY SMTT("r30") DEF ChosenIn
  <2>3. PICK a \in Q1 \cap Q2 : TRUE
    BY QuorumAssumption, SMTT("r30")
  <2>4. QED
    BY <1>1, <2>1, <2>2, <2>3, PxVotedOnce, SMTT("r30") DEF PxInv
<1>2. CASE b1 < b2
  <2>1. PICK Q2 \in Quorums : \A a \in Q2 : VotedForIn(a, v2, b2)
    BY SMTT("r30") DEF ChosenIn
  <2>2. PICK a2 \in Q2 : TRUE
    BY PxQuorumNonEmpty, SMTT("r30")
  <2>3. PxSafeAt(v2, b2)
    BY <2>1, <2>2, PxVotedInv, SMTT("r30") DEF PxInv
  <2>4. PICK Q \in Quorums : \A a \in Q : VotedForIn(a, v2, b1) \/ PxWontVoteIn(a, b1)
    <3>1. b1 \in 0..(b2-1)
      BY <1>2, SMTT("r30")
    <3>2. QED
      BY <2>3, <3>1, SMTT("r30") DEF PxSafeAt
  <2>5. PICK Q1 \in Quorums : \A a \in Q1 : VotedForIn(a, v1, b1)
    BY SMTT("r30") DEF ChosenIn
  <2>6. PICK a \in Q \cap Q1 : TRUE
    BY QuorumAssumption, SMTT("r30")
  <2>7. VotedForIn(a, v2, b1)
    BY <2>4, <2>5, <2>6, SMTT("r30") DEF PxWontVoteIn
  <2>8. QED
    BY <2>5, <2>6, <2>7, PxVotedOnce, SMTT("r30") DEF PxInv
<1>3. QED
  BY <1>1, <1>2, SMTT("r30")

LEMMA PxInvConsistency == PxInv => Consistency
<1> SUFFICES ASSUME PxInv, NEW v1 \in Values, NEW v2 \in Values,
                    Chosen(v1), Chosen(v2)
             PROVE  v1 = v2
  BY SMTT("r30") DEF Consistency
<1>1. PICK b1 \in Ballots : ChosenIn(v1, b1)
  BY SMTT("r30") DEF Chosen
<1>2. PICK b2 \in Ballots : ChosenIn(v2, b2)
  BY SMTT("r30") DEF Chosen
<1>3. CASE b1 =< b2
  BY <1>1, <1>2, <1>3, PxChosenAgree, SMTT("r30")
<1>4. CASE b2 =< b1
  BY <1>1, <1>2, <1>4, PxChosenAgree, SMTT("r30")
<1>5. QED
  BY <1>3, <1>4, SMTT("r30") DEF Ballots
\* END AGENT HELPERS

THEOREM Consistent == Spec => []Consistency
\* BEGIN AGENT PROOF Paxos/Paxos_Consistent.tla
BY PxInvariant, PxInvConsistency, PTL
\* END AGENT PROOF Paxos/Paxos_Consistent.tla

THEOREM Refinement == Spec => C!Spec
\* BEGIN AGENT PROOF Paxos/Paxos_Refinement.tla
<1>1. Init => C!Init
  <2> SUFFICES ASSUME Init PROVE chosenBar = {}
    BY SMTT("r30") DEF C!Init
  <2>1. \A v \in Values : ~ Chosen(v)
    BY PxQuorumNonEmpty, SMTT("r30") DEF Init, Chosen, ChosenIn, VotedForIn
  <2>2. QED
    BY <2>1, SMTT("r30") DEF chosenBar
<1>2. Consistency' /\ [Next]_vars => [C!Next]_chosenBar
  <2> SUFFICES ASSUME Consistency', [Next]_vars
               PROVE  [C!Next]_chosenBar
    BY SMTT("r30")
  <2>1. msgs \subseteq msgs'
    <3>1. CASE UNCHANGED vars
      BY <3>1, SMTT("r30") DEF vars
    <3>2. CASE Next
      BY <3>2, SMTT("r30") DEF Next, Phase1a, Phase1b, Phase2a, Phase2b, Send
    <3>3. QED
      BY <3>1, <3>2, SMTT("r30")
  <2>2. chosenBar \subseteq chosenBar'
    BY <2>1, SMTT("r30") DEF chosenBar, Chosen, ChosenIn, VotedForIn
  <2>3. \A v, w \in chosenBar' : v = w
    BY SMTT("r30") DEF Consistency, chosenBar
  <2>4. CASE chosenBar' = chosenBar
    BY <2>4, SMTT("r30")
  <2>5. CASE chosenBar' # chosenBar
    <3>1. PICK v \in chosenBar' : v \notin chosenBar
      BY <2>2, <2>5, SMTT("r30")
    <3>2. chosenBar' = {v}
      BY <2>3, <3>1, SMTT("r30")
    <3>3. chosenBar = {}
      BY <2>2, <3>1, <3>2, SMTT("r30")
    <3>4. v \in Values
      BY <3>1, SMTT("r30") DEF chosenBar
    <3>5. QED
      BY <3>2, <3>3, <3>4, SMTT("r30") DEF C!Next
  <2>6. QED
    BY <2>4, <2>5, SMTT("r30")
<1>3. QED
  BY <1>1, <1>2, Consistent, PTL DEF Spec, C!Spec
\* END AGENT PROOF Paxos/Paxos_Refinement.tla
====
