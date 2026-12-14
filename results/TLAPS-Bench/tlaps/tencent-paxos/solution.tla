---- MODULE TPaxosWithProof ----
EXTENDS TPaxosWithProofDefs

\* BEGIN AGENT HELPERS
HRec == [maxBal : Int, maxVBal : Int, maxVVal : Value \cup {None}]

HOwn(n) == n.state[n.from]

HVote(n) == HOwn(n).maxBal = HOwn(n).maxVBal

HType(st, ms) ==
  /\ st \in [Participant -> [Participant -> HRec]]
  /\ \A m \in ms : /\ m.from \in Participant
                   /\ m.state \in [Participant -> HRec]
                   /\ m.from \notin m.to

HBnd(st, L, q) ==
  /\ L.maxVBal <= L.maxBal
  /\ L.maxBal <= st[q][q].maxBal
  /\ L.maxVBal <= st[q][q].maxVBal

HGap(ms, L, q) ==
  \A n \in ms : (n.from = q /\ HVote(n)) =>
                   \/ HOwn(n).maxVBal <= L.maxVBal
                   \/ L.maxBal <= HOwn(n).maxVBal

HWit(ms, L) ==
  0 <= L.maxVBal => \E n \in ms : /\ HVote(n)
                                  /\ HOwn(n).maxVBal = L.maxVBal
                                  /\ HOwn(n).maxVVal = L.maxVVal

HLoc(st, ms, L, q) == HBnd(st, L, q) /\ HGap(ms, L, q) /\ HWit(ms, L)

HOneVal(ms) ==
  \A m1, m2 \in ms : (/\ HVote(m1)
                      /\ HVote(m2)
                      /\ HOwn(m1).maxVBal = HOwn(m2).maxVBal
                      /\ 0 <= HOwn(m1).maxVBal)
                     => HOwn(m1).maxVVal = HOwn(m2).maxVVal

HVotedIn(ms, a, c, v) ==
  \E n \in ms : n.from = a /\ HVote(n) /\ HOwn(n).maxVBal = c /\ HOwn(n).maxVVal = v

HNoVote(ms, a, c) ==
  \A n \in ms : (n.from = a /\ HVote(n)) => HOwn(n).maxVBal # c

HSafeAt(st, ms, b, v) ==
  \A c \in 0..(b-1) : \E Q \in Quorum : \A a \in Q :
     \/ HVotedIn(ms, a, c, v)
     \/ c < st[a][a].maxBal /\ HNoVote(ms, a, c)

HSafe(st, ms) ==
  \A m \in ms : HVote(m) => HSafeAt(st, ms, HOwn(m).maxVBal, HOwn(m).maxVVal)

HInv(st, ms) ==
  /\ HType(st, ms)
  /\ \A x, y \in Participant : HLoc(st, ms, st[x][y], y)
  /\ \A m \in ms : \A y \in Participant : HLoc(st, ms, m.state[y], y)
  /\ HOneVal(ms)
  /\ HSafe(st, ms)

HI == HInv(state, msgs)

LEMMA HOwnType ==
  ASSUME NEW st, NEW ms, HType(st, ms), NEW n \in ms
  PROVE  /\ n.from \in Participant
         /\ n.state \in [Participant -> HRec]
         /\ HOwn(n) \in HRec
         /\ HOwn(n).maxBal \in Int
         /\ HOwn(n).maxVBal \in Int
  BY SMTT("r3") DEF HType, HOwn, HRec

LEMMA HLocStable ==
  ASSUME NEW st, NEW ms, NEW st2, NEW ms2, NEW L, NEW q \in Participant,
         HType(st, ms), HType(st2, ms2), L \in HRec,
         HLoc(st, ms, L, q),
         ms \subseteq ms2,
         st[q][q].maxBal <= st2[q][q].maxBal,
         st[q][q].maxVBal <= st2[q][q].maxVBal,
         \A n \in ms2 \ ms : n.from = q => st[q][q].maxBal <= HOwn(n).maxBal
  PROVE  HLoc(st2, ms2, L, q)
<1>1. st[q][q] \in HRec /\ st2[q][q] \in HRec
  BY DEF HType
<1>2. HBnd(st2, L, q)
  BY <1>1, SMTT("r3") DEF HLoc, HBnd, HRec
<1>3. HGap(ms2, L, q)
  <2> SUFFICES ASSUME NEW n \in ms2, n.from = q, HVote(n)
               PROVE  \/ HOwn(n).maxVBal <= L.maxVBal
                      \/ L.maxBal <= HOwn(n).maxVBal
    BY DEF HGap
  <2>1. HOwn(n).maxBal \in Int /\ HOwn(n).maxVBal \in Int
    BY HOwnType
  <2>2. CASE n \in ms
    BY <2>2 DEF HLoc, HGap
  <2>3. CASE n \notin ms
    BY <2>3, <1>1, <2>1, SMTT("r3") DEF HLoc, HBnd, HVote, HRec
  <2> QED BY <2>2, <2>3
<1>4. HWit(ms2, L)
  BY DEF HLoc, HWit
<1> QED BY <1>2, <1>3, <1>4 DEF HLoc

LEMMA HSafeAtStable ==
  ASSUME NEW st, NEW ms, NEW st2, NEW ms2, NEW b, NEW v,
         HType(st, ms), HType(st2, ms2),
         HSafeAt(st, ms, b, v),
         ms \subseteq ms2,
         \A a \in Participant : st[a][a].maxBal <= st2[a][a].maxBal,
         \A n \in ms2 \ ms : st[n.from][n.from].maxBal <= HOwn(n).maxBal
  PROVE  HSafeAt(st2, ms2, b, v)
<1> SUFFICES ASSUME NEW c \in 0..(b-1)
             PROVE  \E Q \in Quorum : \A a \in Q :
                       \/ HVotedIn(ms2, a, c, v)
                       \/ c < st2[a][a].maxBal /\ HNoVote(ms2, a, c)
  BY DEF HSafeAt
<1>1. PICK Q \in Quorum : \A a \in Q :
                       \/ HVotedIn(ms, a, c, v)
                       \/ c < st[a][a].maxBal /\ HNoVote(ms, a, c)
  BY DEF HSafeAt
<1>2. Q \subseteq Participant
  BY QuorumAssumption
<1>3. ASSUME NEW a \in Q
      PROVE  \/ HVotedIn(ms2, a, c, v)
             \/ c < st2[a][a].maxBal /\ HNoVote(ms2, a, c)
  <2>0. a \in Participant /\ st[a][a] \in HRec /\ st2[a][a] \in HRec
    BY <1>2 DEF HType
  <2>1. CASE HVotedIn(ms, a, c, v)
    BY <2>1 DEF HVotedIn
  <2>2. CASE c < st[a][a].maxBal /\ HNoVote(ms, a, c)
    <3>1. c < st2[a][a].maxBal
      BY <2>2, <2>0, SMTT("r3") DEF HRec
    <3>2. HNoVote(ms2, a, c)
      <4> SUFFICES ASSUME NEW n \in ms2, n.from = a, HVote(n)
                   PROVE  HOwn(n).maxVBal # c
        BY DEF HNoVote
      <4>1. HOwn(n).maxBal \in Int /\ HOwn(n).maxVBal \in Int
        BY HOwnType
      <4>2. CASE n \in ms
        BY <4>2, <2>2 DEF HNoVote
      <4>3. CASE n \notin ms
        BY <4>3, <4>1, <2>2, <2>0, SMTT("r3") DEF HVote, HRec
      <4> QED BY <4>2, <4>3
    <3> QED BY <3>1, <3>2
  <2> QED BY <1>1, <2>1, <2>2
<1> QED BY <1>3

LEMMA HGenericStep ==
  ASSUME NEW st, NEW ms, NEW st2, NEW ms2,
         HInv(st, ms),
         HType(st2, ms2),
         ms \subseteq ms2,
         \A n1, n2 \in ms2 \ ms : n1 = n2,
         \A a \in Participant : /\ st[a][a].maxBal <= st2[a][a].maxBal
                                /\ st[a][a].maxVBal <= st2[a][a].maxVBal,
         \A n \in ms2 \ ms : n.state = st2[n.from],
         \A x, y \in Participant : st2[x][y] = st[x][y] \/ HLoc(st2, ms2, st2[x][y], y),
         \A n \in ms2 \ ms : HVote(n) =>
             \/ HWit(ms, HOwn(n))
             \/ /\ HSafeAt(st, ms, HOwn(n).maxVBal, HOwn(n).maxVVal)
                /\ \A w \in ms : HVote(w) => HOwn(w).maxVBal # HOwn(n).maxVBal
  PROVE  HInv(st2, ms2)
<1>1. HType(st, ms)
  BY DEF HInv
<1>2. ASSUME NEW n \in ms2 \ ms
      PROVE  /\ n.from \in Participant
             /\ HOwn(n) = st2[n.from][n.from]
             /\ st[n.from][n.from].maxBal <= HOwn(n).maxBal
  <2>1. n.from \in Participant
    BY HOwnType
  <2>2. HOwn(n) = st2[n.from][n.from]
    BY DEF HOwn
  <2> QED BY <2>1, <2>2
<1>3. ASSUME NEW y \in Participant
      PROVE  \A n \in ms2 \ ms : n.from = y => st[y][y].maxBal <= HOwn(n).maxBal
  BY <1>2
<1>4. ASSUME NEW x \in Participant, NEW y \in Participant
      PROVE  HLoc(st2, ms2, st2[x][y], y)
  <2>1. CASE st2[x][y] = st[x][y]
    <3>1. HLoc(st, ms, st[x][y], y)
      BY DEF HInv
    <3>2. st[x][y] \in HRec
      BY <1>1 DEF HType
    <3>3. HLoc(st2, ms2, st[x][y], y)
      BY <3>1, <3>2, <1>1, <1>3, HLocStable
    <3> QED BY <3>3, <2>1
  <2> QED BY <2>1
<1>5. ASSUME NEW m \in ms2, NEW y \in Participant
      PROVE  HLoc(st2, ms2, m.state[y], y)
  <2>1. CASE m \in ms
    <3>1. HLoc(st, ms, m.state[y], y)
      BY <2>1 DEF HInv
    <3>2. m.state[y] \in HRec
      BY <1>1, <2>1 DEF HType
    <3> QED BY <3>1, <3>2, <1>1, <1>3, HLocStable
  <2>2. CASE m \notin ms
    <3>1. m.from \in Participant /\ m.state = st2[m.from]
      BY <2>2, <1>2
    <3> QED BY <3>1, <1>4
  <2> QED BY <2>1, <2>2
<1>6. HOneVal(ms2)
  <2> SUFFICES ASSUME NEW m1 \in ms2, NEW m2 \in ms2,
                      HVote(m1), HVote(m2),
                      HOwn(m1).maxVBal = HOwn(m2).maxVBal,
                      0 <= HOwn(m1).maxVBal
               PROVE  HOwn(m1).maxVVal = HOwn(m2).maxVVal
    BY DEF HOneVal
  <2>1. CASE m1 \in ms /\ m2 \in ms
    BY <2>1 DEF HInv, HOneVal
  <2>2. CASE m1 \notin ms /\ m2 \notin ms
    BY <2>2
  <2>3. ASSUME NEW n \in ms2 \ ms, NEW w \in ms, HVote(n), HVote(w),
               HOwn(n).maxVBal = HOwn(w).maxVBal, 0 <= HOwn(n).maxVBal
        PROVE  HOwn(n).maxVVal = HOwn(w).maxVVal
    <3>1. CASE HWit(ms, HOwn(n))
      <4>1. PICK u \in ms : /\ HVote(u)
                            /\ HOwn(u).maxVBal = HOwn(n).maxVBal
                            /\ HOwn(u).maxVVal = HOwn(n).maxVVal
        BY <3>1, <2>3 DEF HWit
      <4>2. HOwn(u).maxVVal = HOwn(w).maxVVal
        BY <4>1, <2>3 DEF HInv, HOneVal
      <4> QED BY <4>1, <4>2
    <3>2. CASE \A u \in ms : HVote(u) => HOwn(u).maxVBal # HOwn(n).maxVBal
      BY <3>2, <2>3
    <3> QED BY <3>1, <3>2, <2>3
  <2>4. CASE m1 \notin ms /\ m2 \in ms
    BY <2>4, <2>3
  <2>5. CASE m1 \in ms /\ m2 \notin ms
    BY <2>5, <2>3
  <2> QED BY <2>1, <2>2, <2>4, <2>5
<1>7. HSafe(st2, ms2)
  <2> SUFFICES ASSUME NEW m \in ms2, HVote(m)
               PROVE  HSafeAt(st2, ms2, HOwn(m).maxVBal, HOwn(m).maxVVal)
    BY DEF HSafe
  <2>0. \A n \in ms2 \ ms : st[n.from][n.from].maxBal <= HOwn(n).maxBal
    BY <1>2
  <2>1. ASSUME HSafeAt(st, ms, HOwn(m).maxVBal, HOwn(m).maxVVal)
        PROVE  HSafeAt(st2, ms2, HOwn(m).maxVBal, HOwn(m).maxVVal)
    BY <2>1, <2>0, <1>1, HSafeAtStable
  <2>2. CASE m \in ms
    BY <2>2, <2>1 DEF HInv, HSafe
  <2>3. CASE m \notin ms
    <3>1. CASE HWit(ms, HOwn(m))
      <4>1. CASE HOwn(m).maxVBal < 0
        <5>1. HOwn(m).maxVBal \in Int
          BY HOwnType
        <5> QED BY <4>1, <5>1, SMTT("r3") DEF HSafeAt
      <4>2. CASE 0 <= HOwn(m).maxVBal
        <5>1. PICK u \in ms : /\ HVote(u)
                              /\ HOwn(u).maxVBal = HOwn(m).maxVBal
                              /\ HOwn(u).maxVVal = HOwn(m).maxVVal
          BY <3>1, <4>2 DEF HWit
        <5>2. HSafeAt(st, ms, HOwn(u).maxVBal, HOwn(u).maxVVal)
          BY <5>1 DEF HInv, HSafe
        <5> QED BY <5>1, <5>2, <2>1
      <4> QED BY <4>1, <4>2, HOwnType
    <3>2. CASE HSafeAt(st, ms, HOwn(m).maxVBal, HOwn(m).maxVVal)
      BY <3>2, <2>1
    <3> QED BY <3>1, <3>2, <2>3
  <2> QED BY <2>2, <2>3
<1> QED BY <1>4, <1>5, <1>6, <1>7 DEF HInv

LEMMA HAcceptSafe ==
  ASSUME NEW st, NEW ms, HInv(st, ms),
         NEW p \in Participant, NEW b \in Nat, NEW v, NEW Q \in Quorum,
         \A q \in Q : st[p][q].maxBal = b,
         \/ \A q \in Q : st[p][q].maxVBal = -1
         \/ \E c \in 0..(b-1) : /\ \A r \in Q : st[p][r].maxVBal <= c
                                /\ \E r \in Q : /\ st[p][r].maxVBal = c
                                                /\ st[p][r].maxVVal = v
  PROVE  HSafeAt(st, ms, b, v)
<1>0. HType(st, ms)
  BY DEF HInv
<1>1. Q \subseteq Participant
  BY QuorumAssumption
<1>2. ASSUME NEW r \in Q
      PROVE  /\ st[p][r] \in HRec
             /\ st[r][r] \in HRec
             /\ b <= st[r][r].maxBal
             /\ HGap(ms, st[p][r], r)
             /\ HWit(ms, st[p][r])
  <2>1. r \in Participant
    BY <1>1
  <2>2. st[p][r] \in HRec /\ st[r][r] \in HRec
    BY <2>1, <1>0 DEF HType
  <2>3. HLoc(st, ms, st[p][r], r)
    BY <2>1 DEF HInv
  <2> QED BY <2>2, <2>3, <2>1 DEF HLoc, HBnd
<1> SUFFICES ASSUME NEW d \in 0..(b-1)
             PROVE  \E Q2 \in Quorum : \A a \in Q2 :
                       \/ HVotedIn(ms, a, d, v)
                       \/ d < st[a][a].maxBal /\ HNoVote(ms, a, d)
  BY DEF HSafeAt
\* every member of Q has a ballot above d and no vote strictly between
\* its reported maxVBal and b
<1>3. ASSUME NEW a \in Q, NEW lo \in Int,
             st[p][a].maxVBal <= lo, lo < d
      PROVE  d < st[a][a].maxBal /\ HNoVote(ms, a, d)
  <2>1. d < st[a][a].maxBal
    BY <1>2, <1>3, SMTT("r3") DEF HRec
  <2>2. HNoVote(ms, a, d)
    <3> SUFFICES ASSUME NEW n \in ms, n.from = a, HVote(n)
                 PROVE  HOwn(n).maxVBal # d
      BY DEF HNoVote
    <3>1. HOwn(n).maxVBal \in Int
      BY <1>0, HOwnType
    <3>2. \/ HOwn(n).maxVBal <= st[p][a].maxVBal
          \/ st[p][a].maxBal <= HOwn(n).maxVBal
      BY <1>2 DEF HGap
    <3>3. st[p][a].maxBal = b /\ st[p][a].maxVBal \in Int
      BY <1>2 DEF HRec
    <3> QED BY <3>1, <3>2, <3>3, <1>3, SMTT("r3")
  <2> QED BY <2>1, <2>2
<1>4. CASE \A q \in Q : st[p][q].maxVBal = -1
  <2> SUFFICES ASSUME NEW a \in Q
               PROVE  d < st[a][a].maxBal /\ HNoVote(ms, a, d)
    OBVIOUS
  <2> QED BY <1>4, <1>3, SMTT("r3")
<1>5. CASE \E c \in 0..(b-1) : /\ \A r \in Q : st[p][r].maxVBal <= c
                               /\ \E r \in Q : /\ st[p][r].maxVBal = c
                                               /\ st[p][r].maxVVal = v
  <2>1. PICK c \in 0..(b-1) : /\ \A r \in Q : st[p][r].maxVBal <= c
                              /\ \E r \in Q : /\ st[p][r].maxVBal = c
                                              /\ st[p][r].maxVVal = v
    BY <1>5
  <2>2. PICK r0 \in Q : st[p][r0].maxVBal = c /\ st[p][r0].maxVVal = v
    BY <2>1
  <2>3. PICK w \in ms : /\ HVote(w)
                        /\ HOwn(w).maxVBal = c
                        /\ HOwn(w).maxVVal = v
    <3>1. HWit(ms, st[p][r0])
      BY <1>2
    <3>2. 0 <= c
      BY SMTT("r3")
    <3> QED BY <3>1, <3>2, <2>2 DEF HWit
  <2>4. HSafeAt(st, ms, c, v)
    BY <2>3 DEF HInv, HSafe
  <2>5. CASE d < c
    <3>1. d \in 0..(c-1)
      BY <2>5, SMTT("r3")
    <3> QED BY <3>1, <2>4 DEF HSafeAt
  <2>6. CASE d = c
    <3> SUFFICES ASSUME NEW a \in Q
                 PROVE  \/ HVotedIn(ms, a, d, v)
                        \/ d < st[a][a].maxBal /\ HNoVote(ms, a, d)
      OBVIOUS
    <3>1. d < st[a][a].maxBal
      BY <1>2, <2>6, SMTT("r3") DEF HRec
    <3>2. CASE HNoVote(ms, a, d)
      BY <3>1, <3>2
    <3>3. CASE ~HNoVote(ms, a, d)
      <4>1. PICK n \in ms : n.from = a /\ HVote(n) /\ HOwn(n).maxVBal = d
        BY <3>3 DEF HNoVote
      <4>2. HOwn(n).maxVVal = HOwn(w).maxVVal
        <5>1. 0 <= HOwn(n).maxVBal
          BY <4>1, <2>6, SMTT("r3")
        <5> QED BY <4>1, <2>3, <2>6, <5>1 DEF HInv, HOneVal
      <4> QED BY <4>1, <4>2, <2>3 DEF HVotedIn
    <3> QED BY <3>2, <3>3
  <2>7. CASE c < d
    <3> SUFFICES ASSUME NEW a \in Q
                 PROVE  d < st[a][a].maxBal /\ HNoVote(ms, a, d)
      OBVIOUS
    <3>1. c \in Int
      BY SMTT("r3")
    <3> QED BY <2>1, <2>7, <3>1, <1>3
  <2> QED BY <2>5, <2>6, <2>7, SMTT("r3")
<1> QED BY <1>4, <1>5

LEMMA HPrepareStep ==
  ASSUME HI, NEW p \in Participant, NEW b \in Ballot, Prepare(p, b)
  PROVE  HI'
<1>0. HInv(state, msgs)
  BY DEF HI
<1>1. HType(state, msgs)
  BY <1>0 DEF HInv
<1> DEFINE oS == state[p][p]
<1> DEFINE oNm == [from |-> p, to |-> Participant \ {p}, state |-> state'[p]]
<1>2. /\ oS.maxBal < b
      /\ state' = [state EXCEPT ![p][p].maxBal = b]
      /\ msgs' = msgs \cup {oNm}
  BY DEF Prepare, Send
<1>3. oS \in HRec /\ b \in Int
  BY <1>1 DEF HType, Ballot
<1>4. HLoc(state, msgs, oS, p)
  BY <1>0 DEF HInv
<1>5. oS.maxVBal <= oS.maxBal
  BY <1>4 DEF HLoc, HBnd
<1>6. /\ state' \in [Participant -> [Participant -> HRec]]
      /\ state'[p][p].maxBal = b
      /\ state'[p][p].maxVBal = oS.maxVBal
      /\ state'[p][p].maxVVal = oS.maxVVal
      /\ \A x, y \in Participant : ~(x = p /\ y = p) => state'[x][y] = state[x][y]
  <2>1. state[p] \in [Participant -> HRec]
    BY <1>1 DEF HType
  <2> DEFINE oR == [oS EXCEPT !.maxBal = b]
  <2>2. /\ oR \in HRec
        /\ oR.maxBal = b
        /\ oR.maxVBal = oS.maxVBal
        /\ oR.maxVVal = oS.maxVVal
    BY <1>3, SMTT("r3") DEF HRec
  <2> DEFINE oF == [state[p] EXCEPT ![p] = oR]
  <2>3. /\ oF \in [Participant -> HRec]
        /\ oF[p] = oR
        /\ \A y \in Participant : y # p => oF[y] = state[p][y]
    BY <2>1, <2>2, SMTT("r3")
  <2>4. state' = [state EXCEPT ![p] = oF]
    BY <1>2, SMTT("r3")
  <2>5. /\ state' \in [Participant -> [Participant -> HRec]]
        /\ state'[p] = oF
        /\ \A x \in Participant : x # p => state'[x] = state[x]
    BY <1>1, <2>3, <2>4, SMTT("r3") DEF HType
  <2> QED BY <2>2, <2>3, <2>5, SMTT("r3")
<1>7. /\ oNm.from = p
      /\ oNm.state = state'[p]
      /\ HOwn(oNm) = state'[p][p]
      /\ oNm.from \notin oNm.to
  BY DEF HOwn
<1>8. ~HVote(oNm)
  BY <1>2, <1>3, <1>5, <1>6, <1>7, SMTT("r3") DEF HVote, HRec
<1>9. HType(state', msgs')
  <2>1. state'[p] \in [Participant -> HRec]
    BY <1>6
  <2> QED BY <1>1, <1>2, <1>6, <1>7, <2>1 DEF HType
<1>10. /\ msgs \subseteq msgs'
       /\ \A n1, n2 \in msgs' \ msgs : n1 = n2
       /\ \A n \in msgs' \ msgs : n = oNm
  BY <1>2
<1>11. \A a \in Participant : /\ state[a][a].maxBal <= state'[a][a].maxBal
                              /\ state[a][a].maxVBal <= state'[a][a].maxVBal
  <2> SUFFICES ASSUME NEW a \in Participant
               PROVE  /\ state[a][a].maxBal <= state'[a][a].maxBal
                      /\ state[a][a].maxVBal <= state'[a][a].maxVBal
    OBVIOUS
  <2>1. state[a][a] \in HRec
    BY <1>1 DEF HType
  <2>2. CASE a = p
    BY <2>2, <1>2, <1>3, <1>6, SMTT("r3") DEF HRec
  <2>3. CASE a # p
    BY <2>3, <2>1, <1>6, SMTT("r3") DEF HRec
  <2> QED BY <2>2, <2>3
<1>12. \A n \in msgs' \ msgs : n.state = state'[n.from]
  BY <1>10, <1>7
<1>13. HLoc(state', msgs', state'[p][p], p)
  <2>1. HBnd(state', state'[p][p], p)
    BY <1>2, <1>3, <1>5, <1>6, SMTT("r3") DEF HBnd, HRec
  <2>2. HGap(msgs', state'[p][p], p)
    <3> SUFFICES ASSUME NEW n \in msgs', n.from = p, HVote(n)
                 PROVE  \/ HOwn(n).maxVBal <= state'[p][p].maxVBal
                        \/ state'[p][p].maxBal <= HOwn(n).maxVBal
      BY DEF HGap
    <3>1. n \in msgs
      BY <1>8, <1>2
    <3>2. HLoc(state, msgs, n.state[p], p)
      BY <3>1, <1>0 DEF HInv
    <3>3. HOwn(n).maxVBal <= oS.maxVBal
      BY <3>2 DEF HLoc, HBnd, HOwn
    <3> QED BY <3>3, <1>6
  <2>3. HWit(msgs', state'[p][p])
    <3>1. HWit(msgs, oS)
      BY <1>4 DEF HLoc
    <3> QED BY <3>1, <1>6, <1>10 DEF HWit
  <2> QED BY <2>1, <2>2, <2>3 DEF HLoc
<1>14. \A x, y \in Participant : state'[x][y] = state[x][y] \/ HLoc(state', msgs', state'[x][y], y)
  BY <1>6, <1>13
<1>15. \A n \in msgs' \ msgs : HVote(n) =>
             \/ HWit(msgs, HOwn(n))
             \/ /\ HSafeAt(state, msgs, HOwn(n).maxVBal, HOwn(n).maxVVal)
                /\ \A w \in msgs : HVote(w) => HOwn(w).maxVBal # HOwn(n).maxVBal
  BY <1>8, <1>10
<1>16. HInv(state', msgs')
  BY <1>0, <1>9, <1>10, <1>11, <1>12, <1>14, <1>15, HGenericStep
<1> QED BY <1>16 DEF HI

LEMMA HAcceptStep ==
  ASSUME HI, NEW p \in Participant, NEW b \in Ballot, NEW v \in Value, Accept(p, b, v)
  PROVE  HI'
<1>0. HInv(state, msgs)
  BY DEF HI
<1>1. HType(state, msgs)
  BY <1>0 DEF HInv
<1> DEFINE oS == state[p][p]
<1> DEFINE oNm == [from |-> p, to |-> Participant \ {p}, state |-> state'[p]]
<1>2. /\ ~ \E m \in msgs : m.state[m.from].maxBal = b /\ m.state[m.from].maxVBal = b
      /\ oS.maxBal = b
      /\ oS.maxVBal # b
      /\ \E Q \in Quorum :
            /\ \A q \in Q : state[p][q].maxBal = b
            /\ \/ \A q \in Q : state[p][q].maxVBal = -1
               \/ \E c \in 0..(b-1) :
                     /\ \A r \in Q : state[p][r].maxVBal =< c
                     /\ \E r \in Q : /\ state[p][r].maxVBal = c
                                     /\ state[p][r].maxVVal = v
      /\ state' = [state EXCEPT ![p] = [state[p] EXCEPT
                                        ![p] = [state[p][p] EXCEPT !.maxVBal = b,
                                                                   !.maxVVal = v]]]
      /\ msgs' = msgs \cup {oNm}
  BY DEF Accept, Send
<1>3. oS \in HRec /\ b \in Nat
  BY <1>1 DEF HType, Ballot
<1>4. HLoc(state, msgs, oS, p)
  BY <1>0 DEF HInv
<1>5. oS.maxVBal <= oS.maxBal
  BY <1>4 DEF HLoc, HBnd
<1>6. /\ state' \in [Participant -> [Participant -> HRec]]
      /\ state'[p][p].maxBal = b
      /\ state'[p][p].maxVBal = b
      /\ state'[p][p].maxVVal = v
      /\ \A x, y \in Participant : ~(x = p /\ y = p) => state'[x][y] = state[x][y]
  <2>1. state[p] \in [Participant -> HRec]
    BY <1>1 DEF HType
  <2> DEFINE oR == [oS EXCEPT !.maxVBal = b, !.maxVVal = v]
  <2>2. /\ oR \in HRec
        /\ oR.maxBal = b
        /\ oR.maxVBal = b
        /\ oR.maxVVal = v
    BY <1>2, <1>3, SMTT("r3") DEF HRec
  <2> DEFINE oF == [state[p] EXCEPT ![p] = oR]
  <2>3. /\ oF \in [Participant -> HRec]
        /\ oF[p] = oR
        /\ \A y \in Participant : y # p => oF[y] = state[p][y]
    BY <2>1, <2>2, SMTT("r3")
  <2>4. state' = [state EXCEPT ![p] = oF]
    BY <1>2
  <2>5. /\ state' \in [Participant -> [Participant -> HRec]]
        /\ state'[p] = oF
        /\ \A x \in Participant : x # p => state'[x] = state[x]
    BY <1>1, <2>3, <2>4, SMTT("r3") DEF HType
  <2> QED BY <2>2, <2>3, <2>5, SMTT("r3")
<1>7. /\ oNm.from = p
      /\ oNm.state = state'[p]
      /\ HOwn(oNm) = state'[p][p]
      /\ oNm.from \notin oNm.to
  BY DEF HOwn
<1>8. /\ HVote(oNm)
      /\ HOwn(oNm).maxVBal = b
      /\ HOwn(oNm).maxVVal = v
  BY <1>6, <1>7 DEF HVote
<1>9. HType(state', msgs')
  <2>1. state'[p] \in [Participant -> HRec]
    BY <1>6
  <2> QED BY <1>1, <1>2, <1>6, <1>7, <2>1 DEF HType
<1>10. /\ msgs \subseteq msgs'
       /\ \A n1, n2 \in msgs' \ msgs : n1 = n2
       /\ \A n \in msgs' \ msgs : n = oNm
  BY <1>2
<1>11. \A a \in Participant : /\ state[a][a].maxBal <= state'[a][a].maxBal
                              /\ state[a][a].maxVBal <= state'[a][a].maxVBal
  <2> SUFFICES ASSUME NEW a \in Participant
               PROVE  /\ state[a][a].maxBal <= state'[a][a].maxBal
                      /\ state[a][a].maxVBal <= state'[a][a].maxVBal
    OBVIOUS
  <2>1. state[a][a] \in HRec
    BY <1>1 DEF HType
  <2>2. CASE a = p
    BY <2>2, <1>2, <1>3, <1>5, <1>6, SMTT("r3") DEF HRec
  <2>3. CASE a # p
    BY <2>3, <2>1, <1>6, SMTT("r3") DEF HRec
  <2> QED BY <2>2, <2>3
<1>12. \A n \in msgs' \ msgs : n.state = state'[n.from]
  BY <1>10, <1>7
<1>13. HLoc(state', msgs', state'[p][p], p)
  <2>1. HBnd(state', state'[p][p], p)
    BY <1>6, <1>3, SMTT("r3") DEF HBnd
  <2>2. HGap(msgs', state'[p][p], p)
    <3> SUFFICES ASSUME NEW n \in msgs', n.from = p, HVote(n)
                 PROVE  \/ HOwn(n).maxVBal <= state'[p][p].maxVBal
                        \/ state'[p][p].maxBal <= HOwn(n).maxVBal
      BY DEF HGap
    <3>1. HOwn(n).maxVBal \in Int
      BY <1>9, HOwnType
    <3> QED BY <3>1, <1>6, <1>3, SMTT("r3")
  <2>3. HWit(msgs', state'[p][p])
    BY <1>6, <1>8, <1>2 DEF HWit
  <2> QED BY <2>1, <2>2, <2>3 DEF HLoc
<1>14. \A x, y \in Participant : state'[x][y] = state[x][y] \/ HLoc(state', msgs', state'[x][y], y)
  BY <1>6, <1>13
<1>15. HSafeAt(state, msgs, b, v)
  <2>1. PICK Q \in Quorum :
            /\ \A q \in Q : state[p][q].maxBal = b
            /\ \/ \A q \in Q : state[p][q].maxVBal = -1
               \/ \E c \in 0..(b-1) :
                     /\ \A r \in Q : state[p][r].maxVBal =< c
                     /\ \E r \in Q : /\ state[p][r].maxVBal = c
                                     /\ state[p][r].maxVVal = v
    BY <1>2
  <2> QED BY <2>1, <1>0, <1>3, HAcceptSafe
<1>16. \A w \in msgs : HVote(w) => HOwn(w).maxVBal # b
  BY <1>2 DEF HVote, HOwn
<1>17. \A n \in msgs' \ msgs : HVote(n) =>
             \/ HWit(msgs, HOwn(n))
             \/ /\ HSafeAt(state, msgs, HOwn(n).maxVBal, HOwn(n).maxVVal)
                /\ \A w \in msgs : HVote(w) => HOwn(w).maxVBal # HOwn(n).maxVBal
  BY <1>8, <1>10, <1>15, <1>16
<1>18. HInv(state', msgs')
  BY <1>0, <1>9, <1>10, <1>11, <1>12, <1>14, <1>17, HGenericStep
<1> QED BY <1>18 DEF HI

LEMMA HOnMessageStep ==
  ASSUME HI, NEW q \in Participant, OnMessage(q)
  PROVE  HI'
<1>0. HInv(state, msgs)
  BY DEF HI
<1>1. HType(state, msgs)
  BY <1>0 DEF HInv
<1>2. PICK m \in msgs :
        /\ q \in m.to
        /\ UpdateState(q, m.from, m.state[m.from])
        /\ IF \/ m.state[q].maxBal < state'[q][q].maxBal
              \/ m.state[q].maxVBal < state'[q][q].maxVBal
             THEN msgs' = msgs \cup {[from |-> q, to |-> {m.from}, state |-> state'[q]]}
             ELSE UNCHANGED msgs
  BY DEF OnMessage
<1> DEFINE oP == m.from
<1> DEFINE oPP == m.state[oP]
<1> DEFINE oS == state[q][q]
<1> DEFINE oT == state[q][oP]
<1> DEFINE oMaxB == Max(oS.maxBal, oPP.maxBal)
<1> DEFINE oAdopt == oMaxB <= oPP.maxVBal
<1> DEFINE oNQ == [maxBal |-> oMaxB,
                  maxVBal |-> IF oAdopt THEN oPP.maxVBal ELSE oS.maxVBal,
                  maxVVal |-> IF oAdopt THEN oPP.maxVVal ELSE oS.maxVVal]
<1> DEFINE oNP == [maxBal |-> Max(oT.maxBal, oPP.maxBal),
                  maxVBal |-> Max(oT.maxVBal, oPP.maxVBal),
                  maxVVal |-> IF oT.maxVBal <= oPP.maxVBal THEN oPP.maxVVal ELSE oT.maxVVal]
<1> DEFINE oNm == [from |-> q, to |-> {oP}, state |-> state'[q]]
<1>3. /\ oP \in Participant
      /\ oP # q
      /\ m.state \in [Participant -> HRec]
  BY <1>1, <1>2 DEF HType
<1>4. /\ oPP \in HRec
      /\ oS \in HRec
      /\ oT \in HRec
      /\ state[q] \in [Participant -> HRec]
  BY <1>1, <1>3 DEF HType
<1>5. state' = [state EXCEPT ![q] = [state[q] EXCEPT ![q] = oNQ, ![oP] = oNP]]
  BY <1>2 DEF UpdateState
<1>6. msgs' = msgs \/ msgs' = msgs \cup {oNm}
  BY <1>2
<1>7. /\ oNQ \in HRec
      /\ oNP \in HRec
  BY <1>4, SMTT("r3") DEF HRec, Max
\* Old location invariants that are needed
<1>8. /\ HLoc(state, msgs, oPP, oP)
      /\ HLoc(state, msgs, oS, q)
      /\ HLoc(state, msgs, oT, oP)
  BY <1>0, <1>3 DEF HInv
<1>9. /\ state' \in [Participant -> [Participant -> HRec]]
      /\ state'[q][q] = oNQ
      /\ state'[q][oP] = oNP
      /\ \A x, y \in Participant : ~(x = q /\ (y = q \/ y = oP)) => state'[x][y] = state[x][y]
  <2> DEFINE oF == [state[q] EXCEPT ![q] = oNQ, ![oP] = oNP]
  <2>1. /\ oF \in [Participant -> HRec]
        /\ oF[q] = oNQ
        /\ oF[oP] = oNP
        /\ \A y \in Participant : (y # q /\ y # oP) => oF[y] = state[q][y]
    BY <1>3, <1>4, <1>7, SMTT("r3")
  <2>2. /\ state' \in [Participant -> [Participant -> HRec]]
        /\ state'[q] = oF
        /\ \A x \in Participant : x # q => state'[x] = state[x]
    BY <1>1, <1>5, <2>1, SMTT("r3") DEF HType
  <2> QED BY <2>1, <2>2, SMTT("r3")
<1>10. /\ oNm.from = q
       /\ oNm.state = state'[q]
       /\ HOwn(oNm) = oNQ
       /\ oNm.from \notin oNm.to
  BY <1>3, <1>9 DEF HOwn
<1>11. HType(state', msgs')
  <2>1. state'[q] \in [Participant -> HRec]
    BY <1>9
  <2> QED BY <1>1, <1>6, <1>9, <1>10, <2>1 DEF HType
<1>12. /\ msgs \subseteq msgs'
       /\ \A n1, n2 \in msgs' \ msgs : n1 = n2
       /\ \A n \in msgs' \ msgs : n = oNm
  BY <1>6
\* Arithmetic facts about the new own state of q
<1>13. /\ oPP.maxVBal <= oPP.maxBal
       /\ oS.maxVBal <= oS.maxBal
       /\ oT.maxVBal <= oT.maxBal
  BY <1>8 DEF HLoc, HBnd
<1>14. /\ oS.maxBal <= oNQ.maxBal
       /\ oS.maxVBal <= oNQ.maxVBal
       /\ oNQ.maxVBal <= oNQ.maxBal
       /\ oAdopt => oNQ.maxVBal = oNQ.maxBal
       /\ ~oAdopt => oNQ.maxVBal = oS.maxVBal
  BY <1>4, <1>13, SMTT("r5") DEF HRec, Max
<1>15. \A a \in Participant : /\ state[a][a].maxBal <= state'[a][a].maxBal
                              /\ state[a][a].maxVBal <= state'[a][a].maxVBal
  <2> SUFFICES ASSUME NEW a \in Participant
               PROVE  /\ state[a][a].maxBal <= state'[a][a].maxBal
                      /\ state[a][a].maxVBal <= state'[a][a].maxVBal
    OBVIOUS
  <2>1. state[a][a] \in HRec
    BY <1>1 DEF HType
  <2>2. CASE a = q
    BY <2>2, <1>9, <1>14
  <2>3. CASE a # q
    BY <2>3, <2>1, <1>9, SMTT("r3") DEF HRec
  <2> QED BY <2>2, <2>3
<1>16. \A n \in msgs' \ msgs : n.state = state'[n.from]
  BY <1>12, <1>10
\* the new own state of q is backed by an old vote
<1>17. HWit(msgs, oNQ)
  <2>1. CASE oAdopt
    <3>1. HWit(msgs, oPP)
      BY <1>8 DEF HLoc
    <3> QED BY <3>1, <2>1 DEF HWit
  <2>2. CASE ~oAdopt
    <3>1. HWit(msgs, oS)
      BY <1>8 DEF HLoc
    <3> QED BY <3>1, <2>2 DEF HWit
  <2> QED BY <2>1, <2>2
<1>18. HLoc(state', msgs', oNQ, q)
  <2>1. HBnd(state', oNQ, q)
    BY <1>9, <1>14, <1>7, SMTT("r3") DEF HBnd, HRec
  <2>2. HGap(msgs', oNQ, q)
    <3> SUFFICES ASSUME NEW n \in msgs', n.from = q, HVote(n)
                 PROVE  \/ HOwn(n).maxVBal <= oNQ.maxVBal
                        \/ oNQ.maxBal <= HOwn(n).maxVBal
      BY DEF HGap
    <3>1. HOwn(n).maxVBal \in Int
      BY <1>11, HOwnType
    <3>2. CASE oAdopt
      BY <3>2, <3>1, <1>14, <1>7, SMTT("r3") DEF HRec
    <3>3. CASE ~oAdopt /\ n \in msgs
      <4>1. HLoc(state, msgs, n.state[q], q)
        BY <3>3, <1>0 DEF HInv
      <4>2. HOwn(n).maxVBal <= oS.maxVBal
        BY <4>1 DEF HLoc, HBnd, HOwn
      <4> QED BY <4>2, <3>3, <1>14
    <3>4. CASE n \notin msgs
      <4>1. n = oNm
        BY <3>4, <1>12
      <4>2. HOwn(n) = oNQ
        BY <4>1, <1>10
      <4> QED BY <4>2, <1>7, SMTT("r3") DEF HRec
    <3> QED BY <3>2, <3>3, <3>4
  <2>3. HWit(msgs', oNQ)
    BY <1>17, <1>12 DEF HWit
  <2> QED BY <2>1, <2>2, <2>3 DEF HLoc
<1>19. HLoc(state', msgs', oNP, oP)
  <2>0. state'[oP][oP] = state[oP][oP] /\ state[oP][oP] \in HRec
    BY <1>1, <1>3, <1>9 DEF HType
  <2>1. HBnd(state', oNP, oP)
    <3>1. /\ oT.maxBal <= state[oP][oP].maxBal
          /\ oT.maxVBal <= state[oP][oP].maxVBal
          /\ oPP.maxBal <= state[oP][oP].maxBal
          /\ oPP.maxVBal <= state[oP][oP].maxVBal
      BY <1>8 DEF HLoc, HBnd
    <3> QED BY <3>1, <2>0, <1>4, <1>13, SMTT("r5") DEF HBnd, HRec, Max
  <2>2. HGap(msgs', oNP, oP)
    <3> SUFFICES ASSUME NEW n \in msgs', n.from = oP, HVote(n)
                 PROVE  \/ HOwn(n).maxVBal <= oNP.maxVBal
                        \/ oNP.maxBal <= HOwn(n).maxVBal
      BY DEF HGap
    <3>1. n \in msgs
      BY <1>12, <1>10, <1>3
    <3>2. HOwn(n).maxVBal \in Int
      BY <3>1, <1>1, HOwnType
    <3>3. /\ \/ HOwn(n).maxVBal <= oT.maxVBal
             \/ oT.maxBal <= HOwn(n).maxVBal
          /\ \/ HOwn(n).maxVBal <= oPP.maxVBal
             \/ oPP.maxBal <= HOwn(n).maxVBal
      BY <3>1, <1>8 DEF HLoc, HGap
    <3> QED BY <3>2, <3>3, <1>4, SMTT("r5") DEF HRec, Max
  <2>3. HWit(msgs', oNP)
    <3>1. HWit(msgs, oPP) /\ HWit(msgs, oT)
      BY <1>8 DEF HLoc
    <3>2. CASE oT.maxVBal <= oPP.maxVBal
      <4>1. oNP.maxVBal = oPP.maxVBal /\ oNP.maxVVal = oPP.maxVVal
        BY <3>2, <1>4, SMTT("r3") DEF HRec, Max
      <4> QED BY <4>1, <3>1, <1>12 DEF HWit
    <3>3. CASE ~(oT.maxVBal <= oPP.maxVBal)
      <4>1. oNP.maxVBal = oT.maxVBal /\ oNP.maxVVal = oT.maxVVal
        BY <3>3, <1>4, SMTT("r3") DEF HRec, Max
      <4> QED BY <4>1, <3>1, <1>12 DEF HWit
    <3> QED BY <3>2, <3>3
  <2> QED BY <2>1, <2>2, <2>3 DEF HLoc
<1>20. \A x, y \in Participant : state'[x][y] = state[x][y] \/ HLoc(state', msgs', state'[x][y], y)
  BY <1>9, <1>18, <1>19
<1>21. \A n \in msgs' \ msgs : HVote(n) =>
             \/ HWit(msgs, HOwn(n))
             \/ /\ HSafeAt(state, msgs, HOwn(n).maxVBal, HOwn(n).maxVVal)
                /\ \A w \in msgs : HVote(w) => HOwn(w).maxVBal # HOwn(n).maxVBal
  BY <1>12, <1>10, <1>17
<1>22. HInv(state', msgs')
  BY <1>0, <1>11, <1>12, <1>15, <1>16, <1>20, <1>21, HGenericStep
<1> QED BY <1>22 DEF HI

LEMMA HStutterStep ==
  ASSUME HI, UNCHANGED vars
  PROVE  HI'
<1>1. state' = state /\ msgs' = msgs
  BY DEF vars
<1> QED BY <1>1 DEF HI

LEMMA HNextStep ==
  HI /\ [Next]_vars => HI'
<1> SUFFICES ASSUME HI, [Next]_vars
             PROVE  HI'
  OBVIOUS
<1>1. CASE Next
  <2>1. PICK p \in Participant :
          \/ OnMessage(p)
          \/ \E b \in Ballot : \/ Prepare(p, b)
                               \/ \E v \in Value : Accept(p, b, v)
    BY <1>1 DEF Next
  <2>2. CASE OnMessage(p)
    BY <2>2, HOnMessageStep
  <2>3. CASE \E b \in Ballot : Prepare(p, b)
    BY <2>3, HPrepareStep
  <2>4. CASE \E b \in Ballot : \E v \in Value : Accept(p, b, v)
    BY <2>4, HAcceptStep
  <2> QED BY <2>1, <2>2, <2>3, <2>4
<1>2. CASE UNCHANGED vars
  BY <1>2, HStutterStep
<1> QED BY <1>1, <1>2

LEMMA HInitStep ==
  Init => HI
<1> SUFFICES ASSUME Init
             PROVE  HInv(state, msgs)
  BY DEF HI
<1>1. /\ state = [p \in Participant |-> [q \in Participant |-> InitState]]
      /\ msgs = {}
  BY DEF Init
<1>2. InitState \in HRec
  BY DEF InitState, HRec
<1>3. HType(state, msgs)
  BY <1>1, <1>2 DEF HType
<1>4. ASSUME NEW x \in Participant, NEW y \in Participant
      PROVE  HLoc(state, msgs, state[x][y], y)
  <2>1. state[x][y] = InitState /\ state[y][y] = InitState
    BY <1>1
  <2>2. HBnd(state, state[x][y], y)
    BY <2>1 DEF HBnd, InitState
  <2>3. HGap(msgs, state[x][y], y)
    BY <1>1 DEF HGap
  <2>4. HWit(msgs, state[x][y])
    BY <2>1 DEF HWit, InitState
  <2> QED BY <2>2, <2>3, <2>4 DEF HLoc
<1>5. /\ \A m \in msgs : \A y \in Participant : HLoc(state, msgs, m.state[y], y)
      /\ HOneVal(msgs)
      /\ HSafe(state, msgs)
  BY <1>1 DEF HOneVal, HSafe
<1> QED BY <1>3, <1>4, <1>5 DEF HInv

LEMMA HConsistent ==
  HI => Consistency
<1> SUFFICES ASSUME HI,
                    NEW v1 \in Value, NEW v2 \in Value,
                    Chosen(v1), Chosen(v2)
             PROVE  v1 = v2
  BY DEF Consistency
<1>0. HInv(state, msgs)
  BY DEF HI
<1>1. HType(state, msgs)
  BY <1>0 DEF HInv
<1>2. ASSUME NEW a, NEW c, NEW w, VotedForIn(a, c, w)
      PROVE  HVotedIn(msgs, a, c, w)
  BY <1>2 DEF VotedForIn, HVotedIn, HVote, HOwn
<1>3. ASSUME NEW a1, NEW a2, NEW c \in Nat, NEW w1, NEW w2,
             HVotedIn(msgs, a1, c, w1), HVotedIn(msgs, a2, c, w2)
      PROVE  w1 = w2
  <2>1. PICK n1 \in msgs : n1.from = a1 /\ HVote(n1) /\ HOwn(n1).maxVBal = c /\ HOwn(n1).maxVVal = w1
    BY <1>3 DEF HVotedIn
  <2>2. PICK n2 \in msgs : n2.from = a2 /\ HVote(n2) /\ HOwn(n2).maxVBal = c /\ HOwn(n2).maxVVal = w2
    BY <1>3 DEF HVotedIn
  <2>3. 0 <= c
    BY SMTT("r3")
  <2> QED BY <2>1, <2>2, <2>3, <1>0 DEF HInv, HOneVal
<1>4. ASSUME NEW c1 \in Nat, NEW c2 \in Nat, NEW u1, NEW u2,
             NEW R1 \in Quorum, NEW R2 \in Quorum, c1 < c2,
             \A a \in R1 : HVotedIn(msgs, a, c1, u1),
             \A a \in R2 : HVotedIn(msgs, a, c2, u2)
      PROVE  u1 = u2
  <2>1. PICK a2 \in R2 : TRUE
    BY QuorumAssumption
  <2>2. PICK n2 \in msgs : n2.from = a2 /\ HVote(n2) /\ HOwn(n2).maxVBal = c2 /\ HOwn(n2).maxVVal = u2
    BY <2>1, <1>4 DEF HVotedIn
  <2>3. HSafeAt(state, msgs, c2, u2)
    BY <2>2, <1>0 DEF HInv, HSafe
  <2>4. c1 \in 0..(c2-1)
    BY <1>4, SMTT("r3")
  <2>5. PICK Q \in Quorum : \A a \in Q :
                \/ HVotedIn(msgs, a, c1, u2)
                \/ c1 < state[a][a].maxBal /\ HNoVote(msgs, a, c1)
    BY <2>3, <2>4 DEF HSafeAt
  <2>6. PICK a \in Q \cap R1 : TRUE
    BY QuorumAssumption
  <2>7. HVotedIn(msgs, a, c1, u1)
    BY <2>6, <1>4
  <2>8. ~HNoVote(msgs, a, c1)
    BY <2>7 DEF HVotedIn, HNoVote
  <2>9. HVotedIn(msgs, a, c1, u2)
    BY <2>5, <2>6, <2>8
  <2> QED BY <2>7, <2>9, <1>3
<1>5. PICK b1 \in Ballot, Q1 \in Quorum : \A a \in Q1 : VotedForIn(a, b1, v1)
  BY DEF Chosen, ChosenIn
<1>6. PICK b2 \in Ballot, Q2 \in Quorum : \A a \in Q2 : VotedForIn(a, b2, v2)
  BY DEF Chosen, ChosenIn
<1>7. /\ \A a \in Q1 : HVotedIn(msgs, a, b1, v1)
      /\ \A a \in Q2 : HVotedIn(msgs, a, b2, v2)
  BY <1>5, <1>6, <1>2
<1>8. b1 \in Nat /\ b2 \in Nat
  BY DEF Ballot
<1>9. CASE b1 = b2
  <2>1. PICK a \in Q1 \cap Q2 : TRUE
    BY QuorumAssumption
  <2> QED BY <2>1, <1>7, <1>8, <1>9, <1>3
<1>10. CASE b1 < b2
  BY <1>10, <1>7, <1>8, <1>4
<1>11. CASE b2 < b1
  BY <1>11, <1>7, <1>8, <1>4
<1> QED BY <1>8, <1>9, <1>10, <1>11, SMTT("r3")
\* END AGENT HELPERS

THEOREM Consistent == Spec => []Consistency
\* BEGIN AGENT PROOF tlaplus_examples_TencentPaxos/TPaxosWithProof_Consistent.tla
<1>1. Init => HI
  BY HInitStep
<1>2. HI /\ [Next]_vars => HI'
  BY HNextStep
<1>3. HI => Consistency
  BY HConsistent
<1> QED BY <1>1, <1>2, <1>3, PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_TencentPaxos/TPaxosWithProof_Consistent.tla
====
