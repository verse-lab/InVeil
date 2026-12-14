---- MODULE ivy_examples_hybrid_reliable_broadcast_cisa ----
EXTENDS ivy_examples_hybrid_reliable_broadcast_cisaDefs

\* BEGIN AGENT HELPERS
LOCAL FST == INSTANCE FiniteSetTheorems

(* ---------------------------------------------------------------------- *)
(* Inductive invariant.                                                    *)
(* ---------------------------------------------------------------------- *)

TypeOK ==
  /\ accept \in [Node -> BOOLEAN]
  /\ sentMsg \in [Node -> [Node -> BOOLEAN]]
  /\ rcvMsg \in [Node -> [Node -> BOOLEAN]]

SentAll(n) == \A d \in Node : sentMsg[n][d]

SymRow == \A n \in Node : Symmetric(n) => (SentAll(n) \/ \A d \in Node : ~sentMsg[n][d])

ObRcv == \A s, d \in Node : (Obedient(d) /\ rcvMsg[s][d]) => sentMsg[s][d]

ObAcc == \A n \in Node : (Obedient(n) /\ accept[n]) => HasBQuorumRcv(n, rcvMsg)

NoObInit == \A m \in Node : Obedient(m) => m \notin RcvInit

SafeInv == NoObInit => \A m, d \in Node : Obedient(m) => ~sentMsg[m][d]

CorrA == \A c \in Node : (Correct(c) /\ HasAQuorumRcv(c, rcvMsg)) => SentAll(c)

CorrB == \A c \in Node : (Correct(c) /\ HasBQuorumRcv(c, rcvMsg)) => accept[c]

Inv == TypeOK /\ SymRow /\ ObRcv /\ ObAcc /\ SafeInv /\ CorrA /\ CorrB

Mono ==
  /\ \A x, y \in Node : sentMsg[x][y] => sentMsg'[x][y]
  /\ \A x, y \in Node : (Correct(y) /\ rcvMsg[x][y]) => rcvMsg'[x][y]

(* ---------------------------------------------------------------------- *)
(* Facts about constants.                                                  *)
(* ---------------------------------------------------------------------- *)

LEMMA FaultFacts ==
  \A n \in Node :
    /\ n \in FaultC => (Obedient(n) /\ Symmetric(n) /\ ~Correct(n))
    /\ n \in FaultI => (Obedient(n) /\ ~Symmetric(n) /\ ~Correct(n))
    /\ n \in FaultS => (~Obedient(n) /\ ~Correct(n))
    /\ n \in FaultA => (~Obedient(n) /\ ~Symmetric(n) /\ ~Correct(n))
    /\ Correct(n) => (Obedient(n) /\ Symmetric(n))
BY QuorumAssumption, SMTT("r10") DEF Obedient, Symmetric, Correct

LEMMA QuorumAOb == \A a \in QuorumA : \E n \in Node : InA(n, a) /\ Obedient(n)
BY QuorumAssumption, SMTT("r10")

LEMMA QuorumBSub ==
  \A b \in QuorumB : \E a \in QuorumA :
    \A n \in Node : InA(n, a) => (InB(n, b) /\ Symmetric(n))
BY QuorumAssumption, SMTT("r10")

LEMMA QuorumBOb == \A b \in QuorumB : \E n \in Node : InB(n, b) /\ Obedient(n)
<1>. SUFFICES ASSUME NEW b \in QuorumB PROVE \E n \in Node : InB(n, b) /\ Obedient(n)
  BY SMTT("r10")
<1>1. PICK a \in QuorumA : \A n \in Node : InA(n, a) => (InB(n, b) /\ Symmetric(n))
  BY QuorumBSub, SMTT("r10")
<1>2. PICK n \in Node : InA(n, a) /\ Obedient(n)
  BY QuorumAOb, SMTT("r10")
<1>. QED BY <1>1, <1>2, SMTT("r10")

GoodB == CHOOSE b \in QuorumB : \A n \in Node : InB(n, b) => Correct(n)

LEMMA GoodBProp == GoodB \in QuorumB /\ \A n \in Node : InB(n, GoodB) => Correct(n)
BY QuorumAssumption, SMTT("r10") DEF GoodB

LEMMA SomeCorrect == \E c \in Node : Correct(c)
<1>1. PICK n \in Node : InB(n, GoodB) /\ Obedient(n)
  BY GoodBProp, QuorumBOb, SMTT("r10")
<1>. QED BY <1>1, GoodBProp, SMTT("r10")

LEMMA NoAQuorum ==
  ASSUME NEW n, NEW rm, \A o \in Node : Obedient(o) => ~rm[o][n]
  PROVE  ~HasAQuorumRcv(n, rm)
BY QuorumAOb, SMTT("r10") DEF HasAQuorumRcv

LEMMA NoBQuorum ==
  ASSUME NEW n, NEW rm, \A o \in Node : Obedient(o) => ~rm[o][n]
  PROVE  ~HasBQuorumRcv(n, rm)
BY QuorumBOb, SMTT("r10") DEF HasBQuorumRcv

LEMMA HasAMono ==
  ASSUME NEW n, NEW rm, NEW rm2, \A x \in Node : rm[x][n] => rm2[x][n],
         HasAQuorumRcv(n, rm)
  PROVE  HasAQuorumRcv(n, rm2)
BY SMTT("r10") DEF HasAQuorumRcv

LEMMA HasBMono ==
  ASSUME NEW n, NEW rm, NEW rm2, \A x \in Node : rm[x][n] => rm2[x][n],
         HasBQuorumRcv(n, rm)
  PROVE  HasBQuorumRcv(n, rm2)
BY SMTT("r10") DEF HasBQuorumRcv

(* ---------------------------------------------------------------------- *)
(* Generic step lemmas.                                                    *)
(* ---------------------------------------------------------------------- *)

LEMMA RcvStep ==
  ASSUME Inv, NEW n \in Node, NEW s \in Node, sentMsg[s][n],
         rcvMsg' = [rcvMsg EXCEPT ![s][n] = TRUE],
         accept' = IF HasBQuorumRcv(n, rcvMsg') THEN [accept EXCEPT ![n] = TRUE] ELSE accept,
         sentMsg' \in [Node -> [Node -> BOOLEAN]],
         \A x, y \in Node : sentMsg[x][y] => sentMsg'[x][y],
         \A x \in Node : x # n => sentMsg'[x] = sentMsg[x],
         ~HasAQuorumRcv(n, rcvMsg') => sentMsg' = sentMsg,
         Symmetric(n) => (SentAll(n)' \/ sentMsg'[n] = sentMsg[n]),
         (Correct(n) /\ HasAQuorumRcv(n, rcvMsg')) => SentAll(n)'
  PROVE  Inv' /\ Mono
<1>0. TypeOK BY SMTT("r10") DEF Inv
<1>1. /\ rcvMsg' \in [Node -> [Node -> BOOLEAN]]
      /\ \A x, y \in Node : rcvMsg'[x][y] = IF x = s /\ y = n THEN TRUE ELSE rcvMsg[x][y]
  BY <1>0, SMTT("r10") DEF TypeOK
<1>2. /\ accept' \in [Node -> BOOLEAN]
      /\ \A x \in Node : accept'[x] = IF x = n /\ HasBQuorumRcv(n, rcvMsg') THEN TRUE ELSE accept[x]
  BY <1>0, SMTT("r10") DEF TypeOK
<1>3. TypeOK' BY <1>1, <1>2, SMTT("r10") DEF TypeOK
<1>4. Mono BY <1>1, SMTT("r10") DEF Mono
<1>5. SymRow'
  <2>. SUFFICES ASSUME NEW m \in Node, Symmetric(m)
                PROVE  SentAll(m)' \/ \A d \in Node : ~sentMsg'[m][d]
    BY SMTT("r10") DEF SymRow
  <2>1. CASE sentMsg'[m] = sentMsg[m]
    <3>1. SentAll(m) \/ \A d \in Node : ~sentMsg[m][d] BY SMTT("r10") DEF Inv, SymRow
    <3>. QED BY <3>1, <2>1, SMTT("r10") DEF SentAll
  <2>2. CASE sentMsg'[m] # sentMsg[m]
    <3>1. m = n BY <2>2, SMTT("r10")
    <3>. QED BY <3>1, <2>2, SMTT("r10")
  <2>. QED BY <2>1, <2>2, SMTT("r10")
<1>6. ObRcv'
  <2>. SUFFICES ASSUME NEW x \in Node, NEW d \in Node, Obedient(d), rcvMsg'[x][d]
                PROVE  sentMsg'[x][d]
    BY SMTT("r10") DEF ObRcv
  <2>1. CASE x = s /\ d = n BY <2>1, SMTT("r10")
  <2>2. CASE ~(x = s /\ d = n)
    <3>1. rcvMsg[x][d] BY <2>2, <1>1, SMTT("r10")
    <3>2. sentMsg[x][d] BY <3>1, SMTT("r10") DEF Inv, ObRcv
    <3>. QED BY <3>2, SMTT("r10")
  <2>. QED BY <2>1, <2>2, SMTT("r10")
<1>7. ObAcc'
  <2>. SUFFICES ASSUME NEW m \in Node, Obedient(m), accept'[m]
                PROVE  HasBQuorumRcv(m, rcvMsg')
    BY SMTT("r10") DEF ObAcc
  <2>1. CASE m = n /\ HasBQuorumRcv(n, rcvMsg') BY <2>1, SMTT("r10")
  <2>2. CASE ~(m = n /\ HasBQuorumRcv(n, rcvMsg'))
    <3>1. accept[m] BY <2>2, <1>2, SMTT("r10")
    <3>2. HasBQuorumRcv(m, rcvMsg) BY <3>1, SMTT("r10") DEF Inv, ObAcc
    <3>3. \A x \in Node : rcvMsg[x][m] => rcvMsg'[x][m] BY <1>1, SMTT("r10")
    <3>. QED BY <3>2, <3>3, HasBMono, SMTT("r10")
  <2>. QED BY <2>1, <2>2, SMTT("r10")
<1>8. SafeInv'
  <2>. SUFFICES ASSUME NoObInit, NEW m \in Node, NEW d \in Node, Obedient(m)
                PROVE  ~sentMsg'[m][d]
    BY SMTT("r10") DEF SafeInv, NoObInit
  <2>1. \A x, y \in Node : Obedient(x) => ~sentMsg[x][y] BY SMTT("r10") DEF Inv, SafeInv
  <2>2. CASE m # n BY <2>1, <2>2, SMTT("r10")
  <2>3. CASE m = n
    <3>1. ~Obedient(s) BY <2>1, SMTT("r10")
    <3>2. \A o \in Node : Obedient(o) => ~rcvMsg'[o][n]
      <4>. SUFFICES ASSUME NEW o \in Node, Obedient(o), rcvMsg'[o][n] PROVE FALSE
        BY SMTT("r10")
      <4>1. o # s BY <3>1, SMTT("r10")
      <4>2. rcvMsg[o][n] BY <4>1, <1>1, SMTT("r10")
      <4>3. sentMsg[o][n] BY <4>2, <2>3, SMTT("r10") DEF Inv, ObRcv
      <4>. QED BY <4>3, <2>1, SMTT("r10")
    <3>3. ~HasAQuorumRcv(n, rcvMsg') BY <3>2, NoAQuorum, SMTT("r10")
    <3>. QED BY <3>3, <2>1, <2>3, SMTT("r10")
  <2>. QED BY <2>2, <2>3, SMTT("r10")
<1>9. CorrA'
  <2>. SUFFICES ASSUME NEW m \in Node, Correct(m), HasAQuorumRcv(m, rcvMsg')
                PROVE  SentAll(m)'
    BY SMTT("r10") DEF CorrA
  <2>1. CASE m = n BY <2>1, SMTT("r10")
  <2>2. CASE m # n
    <3>1. \A x \in Node : rcvMsg'[x][m] => rcvMsg[x][m] BY <1>1, <2>2, SMTT("r10")
    <3>2. HasAQuorumRcv(m, rcvMsg) BY <3>1, HasAMono, SMTT("r10")
    <3>3. SentAll(m) BY <3>2, SMTT("r10") DEF Inv, CorrA
    <3>. QED BY <3>3, SMTT("r10") DEF SentAll
  <2>. QED BY <2>1, <2>2, SMTT("r10")
<1>10. CorrB'
  <2>. SUFFICES ASSUME NEW m \in Node, Correct(m), HasBQuorumRcv(m, rcvMsg')
                PROVE  accept'[m]
    BY SMTT("r10") DEF CorrB
  <2>1. CASE m = n BY <2>1, <1>2, SMTT("r10")
  <2>2. CASE m # n
    <3>1. \A x \in Node : rcvMsg'[x][m] => rcvMsg[x][m] BY <1>1, <2>2, SMTT("r10")
    <3>2. HasBQuorumRcv(m, rcvMsg) BY <3>1, HasBMono, SMTT("r10")
    <3>3. accept[m] BY <3>2, SMTT("r10") DEF Inv, CorrB
    <3>. QED BY <3>3, <1>2, <2>2, SMTT("r10")
  <2>. QED BY <2>1, <2>2, SMTT("r10")
<1>. QED BY <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, SMTT("r10") DEF Inv

LEMMA SendStep ==
  ASSUME Inv, NEW n \in Node,
         accept' = accept, rcvMsg' = rcvMsg,
         sentMsg' \in [Node -> [Node -> BOOLEAN]],
         \A x, y \in Node : sentMsg[x][y] => sentMsg'[x][y],
         \A x \in Node : x # n => sentMsg'[x] = sentMsg[x],
         Symmetric(n) => (SentAll(n)' \/ sentMsg'[n] = sentMsg[n]),
         (NoObInit /\ Obedient(n)) => sentMsg'[n] = sentMsg[n]
  PROVE  Inv' /\ Mono
<1>0. TypeOK BY SMTT("r10") DEF Inv
<1>3. TypeOK' BY <1>0, SMTT("r10") DEF TypeOK
<1>4. Mono BY SMTT("r10") DEF Mono
<1>5. SymRow'
  <2>. SUFFICES ASSUME NEW m \in Node, Symmetric(m)
                PROVE  SentAll(m)' \/ \A d \in Node : ~sentMsg'[m][d]
    BY SMTT("r10") DEF SymRow
  <2>1. CASE sentMsg'[m] = sentMsg[m]
    <3>1. SentAll(m) \/ \A d \in Node : ~sentMsg[m][d] BY SMTT("r10") DEF Inv, SymRow
    <3>. QED BY <3>1, <2>1, SMTT("r10") DEF SentAll
  <2>2. CASE sentMsg'[m] # sentMsg[m]
    <3>1. m = n BY <2>2, SMTT("r10")
    <3>. QED BY <3>1, <2>2, SMTT("r10")
  <2>. QED BY <2>1, <2>2, SMTT("r10")
<1>6. ObRcv'
  <2>. SUFFICES ASSUME NEW x \in Node, NEW d \in Node, Obedient(d), rcvMsg'[x][d]
                PROVE  sentMsg'[x][d]
    BY SMTT("r10") DEF ObRcv
  <2>. QED BY SMTT("r10") DEF Inv, ObRcv
<1>7. ObAcc'
  <2>. SUFFICES ASSUME NEW m \in Node, Obedient(m), accept'[m]
                PROVE  HasBQuorumRcv(m, rcvMsg')
    BY SMTT("r10") DEF ObAcc
  <2>. QED BY SMTT("r10") DEF Inv, ObAcc
<1>8. SafeInv'
  <2>. SUFFICES ASSUME NoObInit, NEW m \in Node, NEW d \in Node, Obedient(m)
                PROVE  ~sentMsg'[m][d]
    BY SMTT("r10") DEF SafeInv, NoObInit
  <2>1. \A x, y \in Node : Obedient(x) => ~sentMsg[x][y] BY SMTT("r10") DEF Inv, SafeInv
  <2>. QED BY <2>1, SMTT("r10")
<1>9. CorrA'
  <2>. SUFFICES ASSUME NEW m \in Node, Correct(m), HasAQuorumRcv(m, rcvMsg')
                PROVE  SentAll(m)'
    BY SMTT("r10") DEF CorrA
  <2>1. SentAll(m) BY SMTT("r10") DEF Inv, CorrA
  <2>. QED BY <2>1, SMTT("r10") DEF SentAll
<1>10. CorrB'
  <2>. SUFFICES ASSUME NEW m \in Node, Correct(m), HasBQuorumRcv(m, rcvMsg')
                PROVE  accept'[m]
    BY SMTT("r10") DEF CorrB
  <2>. QED BY SMTT("r10") DEF Inv, CorrB
<1>. QED BY <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, SMTT("r10") DEF Inv

LEMMA StateSAStep ==
  ASSUME Inv, NEW n \in Node, ~Obedient(n),
         sentMsg' = sentMsg,
         accept' \in [Node -> BOOLEAN],
         \A x \in Node : x # n => accept'[x] = accept[x],
         rcvMsg' \in [Node -> [Node -> BOOLEAN]],
         \A x, y \in Node : y # n => rcvMsg'[x][y] = rcvMsg[x][y]
  PROVE  Inv' /\ Mono
<1>0. TypeOK BY SMTT("r10") DEF Inv
<1>a. \A m \in Node : Correct(m) => Obedient(m) BY FaultFacts, SMTT("r10")
<1>3. TypeOK' BY <1>0, SMTT("r10") DEF TypeOK
<1>4. Mono BY <1>a, SMTT("r10") DEF Mono
<1>5. SymRow' BY SMTT("r10") DEF Inv, SymRow, SentAll
<1>6. ObRcv'
  <2>. SUFFICES ASSUME NEW x \in Node, NEW d \in Node, Obedient(d), rcvMsg'[x][d]
                PROVE  sentMsg'[x][d]
    BY SMTT("r10") DEF ObRcv
  <2>1. d # n BY SMTT("r10")
  <2>2. rcvMsg[x][d] BY <2>1, SMTT("r10")
  <2>. QED BY <2>2, SMTT("r10") DEF Inv, ObRcv
<1>7. ObAcc'
  <2>. SUFFICES ASSUME NEW m \in Node, Obedient(m), accept'[m]
                PROVE  HasBQuorumRcv(m, rcvMsg')
    BY SMTT("r10") DEF ObAcc
  <2>1. m # n BY SMTT("r10")
  <2>2. accept[m] BY <2>1, SMTT("r10")
  <2>3. HasBQuorumRcv(m, rcvMsg) BY <2>2, SMTT("r10") DEF Inv, ObAcc
  <2>4. \A x \in Node : rcvMsg[x][m] => rcvMsg'[x][m] BY <2>1, SMTT("r10")
  <2>. QED BY <2>3, <2>4, HasBMono, SMTT("r10")
<1>8. SafeInv' BY SMTT("r10") DEF Inv, SafeInv, NoObInit
<1>9. CorrA'
  <2>. SUFFICES ASSUME NEW m \in Node, Correct(m), HasAQuorumRcv(m, rcvMsg')
                PROVE  SentAll(m)'
    BY SMTT("r10") DEF CorrA
  <2>1. m # n BY <1>a, SMTT("r10")
  <2>2. \A x \in Node : rcvMsg'[x][m] => rcvMsg[x][m] BY <2>1, SMTT("r10")
  <2>3. HasAQuorumRcv(m, rcvMsg) BY <2>2, HasAMono, SMTT("r10")
  <2>4. SentAll(m) BY <2>3, SMTT("r10") DEF Inv, CorrA
  <2>. QED BY <2>4, SMTT("r10") DEF SentAll
<1>10. CorrB'
  <2>. SUFFICES ASSUME NEW m \in Node, Correct(m), HasBQuorumRcv(m, rcvMsg')
                PROVE  accept'[m]
    BY SMTT("r10") DEF CorrB
  <2>1. m # n BY <1>a, SMTT("r10")
  <2>2. \A x \in Node : rcvMsg'[x][m] => rcvMsg[x][m] BY <2>1, SMTT("r10")
  <2>3. HasBQuorumRcv(m, rcvMsg) BY <2>2, HasBMono, SMTT("r10")
  <2>4. accept[m] BY <2>3, SMTT("r10") DEF Inv, CorrB
  <2>. QED BY <2>4, <2>1, SMTT("r10")
<1>. QED BY <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, SMTT("r10") DEF Inv

(* ---------------------------------------------------------------------- *)
(* Each action preserves the invariant and is monotone.                    *)
(* ---------------------------------------------------------------------- *)

LEMMA ActReceiveInit ==
  ASSUME Inv, NEW n \in Node, ReceiveInit(n)
  PROVE  Inv' /\ Mono
<1>0. TypeOK BY SMTT("r10") DEF Inv
<1>1. /\ sentMsg' = SendAllFrom(sentMsg, n)
      /\ accept' = accept /\ rcvMsg' = rcvMsg
      /\ n \in RcvInit
  BY SMTT("r10") DEF ReceiveInit
<1>2. \A x, y \in Node : sentMsg'[x][y] = IF x = n THEN TRUE ELSE sentMsg[x][y]
  BY <1>1, SMTT("r10") DEF SendAllFrom
<1>3. sentMsg' \in [Node -> [Node -> BOOLEAN]] BY <1>0, <1>1, SMTT("r10") DEF SendAllFrom, TypeOK
<1>4. \A x \in Node : x # n => sentMsg'[x] = sentMsg[x] BY <1>1, SMTT("r10") DEF SendAllFrom
<1>5. SentAll(n)' BY <1>2, SMTT("r10") DEF SentAll
<1>6. (NoObInit /\ Obedient(n)) => sentMsg'[n] = sentMsg[n] BY <1>1, SMTT("r10") DEF NoObInit
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, SendStep, SMTT("r10")

LEMMA ActReceiveMsg ==
  ASSUME Inv, NEW n \in Node, NEW s \in Node, ReceiveMsg(n, s)
  PROVE  Inv' /\ Mono
<1>0. TypeOK BY SMTT("r10") DEF Inv
<1>1. /\ sentMsg[s][n]
      /\ rcvMsg' = [rcvMsg EXCEPT ![s][n] = TRUE]
      /\ accept' = IF HasBQuorumRcv(n, rcvMsg') THEN [accept EXCEPT ![n] = TRUE] ELSE accept
      /\ sentMsg' = IF HasAQuorumRcv(n, rcvMsg') THEN SendAllFrom(sentMsg, n) ELSE sentMsg
  BY SMTT("r10") DEF ReceiveMsg
<1>2. CASE HasAQuorumRcv(n, rcvMsg')
  <2>1. sentMsg' = SendAllFrom(sentMsg, n) BY <1>1, <1>2, SMTT("r10")
  <2>2. \A x, y \in Node : sentMsg'[x][y] = IF x = n THEN TRUE ELSE sentMsg[x][y]
    BY <2>1, SMTT("r10") DEF SendAllFrom
  <2>3. sentMsg' \in [Node -> [Node -> BOOLEAN]] BY <1>0, <2>1, SMTT("r10") DEF SendAllFrom, TypeOK
  <2>4. \A x \in Node : x # n => sentMsg'[x] = sentMsg[x] BY <2>1, SMTT("r10") DEF SendAllFrom
  <2>5. SentAll(n)' BY <2>2, SMTT("r10") DEF SentAll
  <2>. QED BY <1>1, <1>2, <2>2, <2>3, <2>4, <2>5, RcvStep, SMTT("r10")
<1>3. CASE ~HasAQuorumRcv(n, rcvMsg')
  <2>1. sentMsg' = sentMsg BY <1>1, <1>3, SMTT("r10")
  <2>. QED BY <1>0, <1>1, <1>3, <2>1, RcvStep, SMTT("r10") DEF TypeOK
<1>. QED BY <1>2, <1>3, SMTT("r10")

LEMMA ActReceiveMsgC ==
  ASSUME Inv, NEW n \in Node, NEW s \in Node, ReceiveMsgC(n, s)
  PROVE  Inv' /\ Mono
<1>0. TypeOK BY SMTT("r10") DEF Inv
<1>a. ~Correct(n) BY FaultFacts, SMTT("r10") DEF ReceiveMsgC
<1>1. PICK send \in BOOLEAN :
        /\ sentMsg[s][n]
        /\ rcvMsg' = [rcvMsg EXCEPT ![s][n] = TRUE]
        /\ accept' = IF HasBQuorumRcv(n, rcvMsg') THEN [accept EXCEPT ![n] = TRUE] ELSE accept
        /\ sentMsg' = IF HasAQuorumRcv(n, rcvMsg') /\ send THEN SendAllFrom(sentMsg, n) ELSE sentMsg
  BY SMTT("r10") DEF ReceiveMsgC
<1>2. CASE HasAQuorumRcv(n, rcvMsg') /\ send
  <2>1. sentMsg' = SendAllFrom(sentMsg, n) BY <1>1, <1>2, SMTT("r10")
  <2>2. \A x, y \in Node : sentMsg'[x][y] = IF x = n THEN TRUE ELSE sentMsg[x][y]
    BY <2>1, SMTT("r10") DEF SendAllFrom
  <2>3. sentMsg' \in [Node -> [Node -> BOOLEAN]] BY <1>0, <2>1, SMTT("r10") DEF SendAllFrom, TypeOK
  <2>4. \A x \in Node : x # n => sentMsg'[x] = sentMsg[x] BY <2>1, SMTT("r10") DEF SendAllFrom
  <2>5. SentAll(n)' BY <2>2, SMTT("r10") DEF SentAll
  <2>. QED BY <1>1, <1>2, <1>a, <2>2, <2>3, <2>4, <2>5, RcvStep, SMTT("r10")
<1>3. CASE ~(HasAQuorumRcv(n, rcvMsg') /\ send)
  <2>1. sentMsg' = sentMsg BY <1>1, <1>3, SMTT("r10")
  <2>. QED BY <1>0, <1>1, <1>a, <2>1, RcvStep, SMTT("r10") DEF TypeOK
<1>. QED BY <1>2, <1>3, SMTT("r10")

LEMMA ActReceiveInitI ==
  ASSUME Inv, NEW n \in Node, ReceiveInitI(n)
  PROVE  Inv' /\ Mono
<1>0. TypeOK BY SMTT("r10") DEF Inv
<1>a. Obedient(n) /\ ~Symmetric(n) BY FaultFacts, SMTT("r10") DEF ReceiveInitI
<1>1. PICK newRow \in [Node -> BOOLEAN] :
        /\ \A dst \in Node : sentMsg[n][dst] => newRow[dst]
        /\ sentMsg' = [sentMsg EXCEPT ![n] = newRow]
        /\ accept' = accept /\ rcvMsg' = rcvMsg
        /\ n \in RcvInit
  BY SMTT("r10") DEF ReceiveInitI
<1>2. \A x \in Node : sentMsg'[x] = IF x = n THEN newRow ELSE sentMsg[x]
  BY <1>0, <1>1, SMTT("r10") DEF TypeOK
<1>3. sentMsg' \in [Node -> [Node -> BOOLEAN]] BY <1>0, <1>1, SMTT("r10") DEF TypeOK
<1>4. \A x, y \in Node : sentMsg[x][y] => sentMsg'[x][y] BY <1>1, <1>2, SMTT("r10")
<1>5. ~NoObInit BY <1>a, <1>1, SMTT("r10") DEF NoObInit
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>a, SendStep, SMTT("r10")

LEMMA ActReceiveMsgI ==
  ASSUME Inv, NEW n \in Node, NEW s \in Node, ReceiveMsgI(n, s)
  PROVE  Inv' /\ Mono
<1>0. TypeOK BY SMTT("r10") DEF Inv
<1>a. ~Correct(n) /\ ~Symmetric(n) BY FaultFacts, SMTT("r10") DEF ReceiveMsgI
<1>1. /\ sentMsg[s][n]
      /\ rcvMsg' = [rcvMsg EXCEPT ![s][n] = TRUE]
      /\ accept' = IF HasBQuorumRcv(n, rcvMsg') THEN [accept EXCEPT ![n] = TRUE] ELSE accept
  BY SMTT("r10") DEF ReceiveMsgI
<1>2. PICK newRow \in [Node -> BOOLEAN] :
        /\ IF HasAQuorumRcv(n, rcvMsg')
             THEN \A dst \in Node : sentMsg[n][dst] => newRow[dst]
             ELSE newRow = sentMsg[n]
        /\ sentMsg' = [sentMsg EXCEPT ![n] = newRow]
  BY <1>1, SMTT("r10") DEF ReceiveMsgI
<1>3. \A x \in Node : sentMsg'[x] = IF x = n THEN newRow ELSE sentMsg[x]
  BY <1>0, <1>2, SMTT("r10") DEF TypeOK
<1>4. sentMsg' \in [Node -> [Node -> BOOLEAN]] BY <1>0, <1>2, SMTT("r10") DEF TypeOK
<1>5. \A dst \in Node : sentMsg[n][dst] => newRow[dst] BY <1>2, SMTT("r10")
<1>6. \A x, y \in Node : sentMsg[x][y] => sentMsg'[x][y] BY <1>3, <1>5, SMTT("r10")
<1>7. ~HasAQuorumRcv(n, rcvMsg') => sentMsg' = sentMsg
  <2>. SUFFICES ASSUME ~HasAQuorumRcv(n, rcvMsg') PROVE sentMsg' = sentMsg
    BY SMTT("r10")
  <2>1. newRow = sentMsg[n] BY <1>2, SMTT("r10")
  <2>. QED BY <2>1, <1>3, <1>4, <1>0, SMTT("r10") DEF TypeOK
<1>. QED BY <1>1, <1>3, <1>4, <1>6, <1>7, <1>a, RcvStep, SMTT("r10")

LEMMA ActFaultySendS ==
  ASSUME Inv, NEW n \in Node, FaultySendS(n)
  PROVE  Inv' /\ Mono
<1>0. TypeOK BY SMTT("r10") DEF Inv
<1>a. ~Obedient(n) BY FaultFacts, SMTT("r10") DEF FaultySendS
<1>1. /\ sentMsg' = SendAllFrom(sentMsg, n)
      /\ accept' = accept /\ rcvMsg' = rcvMsg
  BY SMTT("r10") DEF FaultySendS
<1>2. \A x, y \in Node : sentMsg'[x][y] = IF x = n THEN TRUE ELSE sentMsg[x][y]
  BY <1>1, SMTT("r10") DEF SendAllFrom
<1>3. sentMsg' \in [Node -> [Node -> BOOLEAN]] BY <1>0, <1>1, SMTT("r10") DEF SendAllFrom, TypeOK
<1>4. \A x \in Node : x # n => sentMsg'[x] = sentMsg[x] BY <1>1, SMTT("r10") DEF SendAllFrom
<1>5. SentAll(n)' BY <1>2, SMTT("r10") DEF SentAll
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>a, SendStep, SMTT("r10")

LEMMA ActFaultyStateSA ==
  ASSUME Inv, NEW n \in Node, FaultyStateSA(n)
  PROVE  Inv' /\ Mono
<1>0. TypeOK BY SMTT("r10") DEF Inv
<1>a. ~Obedient(n) BY FaultFacts, SMTT("r10") DEF FaultyStateSA
<1>1. PICK newAccept \in BOOLEAN, newCol \in [Node -> BOOLEAN] :
        /\ accept' = [accept EXCEPT ![n] = newAccept]
        /\ rcvMsg' = SetReceiveColumn(rcvMsg, n, newCol)
        /\ sentMsg' = sentMsg
  BY SMTT("r10") DEF FaultyStateSA
<1>2. /\ accept' \in [Node -> BOOLEAN]
      /\ \A x \in Node : x # n => accept'[x] = accept[x]
  BY <1>0, <1>1, SMTT("r10") DEF TypeOK
<1>3. /\ rcvMsg' \in [Node -> [Node -> BOOLEAN]]
      /\ \A x, y \in Node : y # n => rcvMsg'[x][y] = rcvMsg[x][y]
  BY <1>0, <1>1, SMTT("r10") DEF TypeOK, SetReceiveColumn
<1>. QED BY <1>1, <1>2, <1>3, <1>a, StateSAStep, SMTT("r10")

LEMMA ActFaultySendA ==
  ASSUME Inv, NEW n \in Node, FaultySendA(n)
  PROVE  Inv' /\ Mono
<1>0. TypeOK BY SMTT("r10") DEF Inv
<1>a. ~Obedient(n) /\ ~Symmetric(n) BY FaultFacts, SMTT("r10") DEF FaultySendA
<1>1. PICK newRow \in [Node -> BOOLEAN] :
        /\ \A dst \in Node : sentMsg[n][dst] => newRow[dst]
        /\ sentMsg' = [sentMsg EXCEPT ![n] = newRow]
        /\ accept' = accept /\ rcvMsg' = rcvMsg
  BY SMTT("r10") DEF FaultySendA
<1>2. \A x \in Node : sentMsg'[x] = IF x = n THEN newRow ELSE sentMsg[x]
  BY <1>0, <1>1, SMTT("r10") DEF TypeOK
<1>3. sentMsg' \in [Node -> [Node -> BOOLEAN]] BY <1>0, <1>1, SMTT("r10") DEF TypeOK
<1>4. \A x, y \in Node : sentMsg[x][y] => sentMsg'[x][y] BY <1>1, <1>2, SMTT("r10")
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>a, SendStep, SMTT("r10")

LEMMA ActStutter ==
  ASSUME Inv, UNCHANGED vars
  PROVE  Inv' /\ Mono
<1>0. TypeOK BY SMTT("r10") DEF Inv
<1>1. accept' = accept /\ sentMsg' = sentMsg /\ rcvMsg' = rcvMsg BY SMTT("r10") DEF vars
<1>2. PICK n \in Node : TRUE BY TypeAssumption, SMTT("r10")
<1>. QED BY <1>0, <1>1, SendStep, SMTT("r10") DEF TypeOK

LEMMA NextStep == Inv /\ [Next]_vars => Inv' /\ Mono
<1>. SUFFICES ASSUME Inv, [Next]_vars PROVE Inv' /\ Mono
  BY SMTT("r10")
<1>1. CASE \E n \in Node : ReceiveInit(n) BY <1>1, ActReceiveInit, SMTT("r10")
<1>2. CASE \E n, s \in Node : ReceiveMsg(n, s) BY <1>2, ActReceiveMsg, SMTT("r10")
<1>3. CASE \E n, s \in Node : ReceiveMsgC(n, s) BY <1>3, ActReceiveMsgC, SMTT("r10")
<1>4. CASE \E n \in Node : ReceiveInitI(n) BY <1>4, ActReceiveInitI, SMTT("r10")
<1>5. CASE \E n, s \in Node : ReceiveMsgI(n, s) BY <1>5, ActReceiveMsgI, SMTT("r10")
<1>6. CASE \E n \in Node : FaultySendS(n) BY <1>6, ActFaultySendS, SMTT("r10")
<1>7. CASE \E n \in Node : FaultyStateSA(n) BY <1>7, ActFaultyStateSA, SMTT("r10")
<1>8. CASE \E n \in Node : FaultySendA(n) BY <1>8, ActFaultySendA, SMTT("r10")
<1>9. CASE UNCHANGED vars BY <1>9, ActStutter, SMTT("r10")
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, SMTT("r10") DEF Next

LEMMA InitInv == Init => Inv
<1>. SUFFICES ASSUME Init PROVE Inv
  BY SMTT("r10")
<1>1. TypeOK BY SMTT("r10") DEF Init, TypeOK
<1>2. \A x, y \in Node : ~sentMsg[x][y] /\ ~rcvMsg[x][y] BY SMTT("r10") DEF Init
<1>3. \A x \in Node : ~accept[x] BY SMTT("r10") DEF Init
<1>4. SymRow BY <1>2, SMTT("r10") DEF SymRow
<1>5. ObRcv BY <1>2, SMTT("r10") DEF ObRcv
<1>6. ObAcc BY <1>3, SMTT("r10") DEF ObAcc
<1>7. SafeInv BY <1>2, SMTT("r10") DEF SafeInv
<1>8. CorrA
  <2>. SUFFICES ASSUME NEW c \in Node, Correct(c), HasAQuorumRcv(c, rcvMsg) PROVE FALSE
    BY SMTT("r10") DEF CorrA
  <2>. QED BY <1>2, NoAQuorum, SMTT("r10")
<1>9. CorrB
  <2>. SUFFICES ASSUME NEW c \in Node, Correct(c), HasBQuorumRcv(c, rcvMsg) PROVE FALSE
    BY SMTT("r10") DEF CorrB
  <2>. QED BY <1>2, NoBQuorum, SMTT("r10")
<1>. QED BY <1>1, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, SMTT("r10") DEF Inv

LEMMA InvSpec == SafetySpec => []Inv
BY InitInv, NextStep, PTL DEF SafetySpec

LEMMA InvUnforg == Inv => Unforgeability
<1>. SUFFICES ASSUME Inv, NEW n \in Node, Obedient(n), accept[n], NoObInit PROVE FALSE
  BY SMTT("r10") DEF Unforgeability, NoObInit
<1>1. HasBQuorumRcv(n, rcvMsg) BY SMTT("r10") DEF Inv, ObAcc
<1>2. \A o \in Node : Obedient(o) => ~rcvMsg[o][n] BY SMTT("r10") DEF Inv, ObRcv, SafeInv
<1>. QED BY <1>1, <1>2, NoBQuorum, SMTT("r10")

LEMMA SpecInv == Spec => []Inv
BY InvSpec, PTL DEF Spec

LEMMA MonoSent ==
  ASSUME NEW s \in Node, NEW d \in Node
  PROVE  Inv /\ sentMsg[s][d] /\ [Next]_vars => (sentMsg[s][d])'
BY NextStep, SMTT("r10") DEF Mono

LEMMA MonoRcv ==
  ASSUME NEW s \in Node, NEW d \in Node, Correct(d)
  PROVE  Inv /\ rcvMsg[s][d] /\ [Next]_vars => (rcvMsg[s][d])'
BY NextStep, SMTT("r10") DEF Mono

(* ---------------------------------------------------------------------- *)
(* Liveness: individual fairness steps.                                    *)
(* ---------------------------------------------------------------------- *)

FamP(k, p) == IF k THEN (sentMsg[p[1]][p[2]] => rcvMsg[p[1]][p[2]]) ELSE SentAll(p)
EvAlP(k, p) == <>[]FamP(k, p)
CombP(k, U) == (\A p \in U : EvAlP(k, p)) => <>[](\A p \in U : FamP(k, p))

FairRcvOp(n, s) == WF_vars(CorrectReceiveMsg(n, s))
FairIniOp(n) == WF_vars(CorrectReceiveInit(n))

LEMMA FairRcvSpec ==
  ASSUME NEW c \in Node, NEW t \in Node, Correct(c)
  PROVE  Spec => FairRcvOp(c, t)
<1>1. Spec => \A n, s \in Node : Correct(n) => FairRcvOp(n, s)
  BY PTL DEF Spec, FairRcvOp
<1>. QED BY <1>1, SMTT("r10")

LEMMA FairIniSpec ==
  ASSUME NEW c \in Node, Correct(c), c \in RcvInit
  PROVE  Spec => FairIniOp(c)
<1>1. Spec => \A n \in Node : (Correct(n) /\ n \in RcvInit) => FairIniOp(n)
  BY PTL DEF Spec, FairIniOp
<1>. QED BY <1>1, SMTT("r10")

LEMMA RecvLive ==
  ASSUME NEW c \in Node, NEW src \in Node, Correct(c)
  PROVE  Spec => EvAlP(TRUE, <<src, c>>)
<1>1. Inv /\ sentMsg[src][c] /\ [Next]_vars => (sentMsg[src][c])'
  BY MonoSent, SMTT("r10")
<1>2. Inv /\ rcvMsg[src][c] /\ [Next]_vars => (rcvMsg[src][c])'
  BY MonoRcv, SMTT("r10")
<1>3. Inv /\ sentMsg[src][c] /\ ~rcvMsg[src][c] /\ <<CorrectReceiveMsg(c, src)>>_vars
        => (rcvMsg[src][c])'
  BY SMTT("r10") DEF Inv, TypeOK, CorrectReceiveMsg, ReceiveMsg
<1>4. Inv /\ sentMsg[src][c] /\ ~rcvMsg[src][c] => ENABLED <<CorrectReceiveMsg(c, src)>>_vars
  BY ExpandENABLED, SMTT("r10") DEF CorrectReceiveMsg, ReceiveMsg, vars, Inv, TypeOK
<1>5. Spec => []Inv /\ [][Next]_vars /\ WF_vars(CorrectReceiveMsg(c, src))
  <2>1. Spec => FairRcvOp(c, src) BY FairRcvSpec, SMTT("r10")
  <2>. QED BY <2>1, SpecInv, PTL DEF Spec, SafetySpec, FairRcvOp
<1>6. Spec => <>[](sentMsg[src][c] => rcvMsg[src][c])
  BY <1>1, <1>2, <1>3, <1>4, <1>5, PTL
<1>7. FamP(TRUE, <<src, c>>) <=> (sentMsg[src][c] => rcvMsg[src][c])
  BY SMTT("r10") DEF FamP
<1>. QED BY <1>6, <1>7, PTL DEF EvAlP

LEMMA InitLive ==
  ASSUME NEW c \in Node, Correct(c), c \in RcvInit
  PROVE  Spec => EvAlP(FALSE, c)
<1>1. Inv /\ SentAll(c) /\ [Next]_vars => SentAll(c)'
  BY NextStep, SMTT("r10") DEF Mono, SentAll
<1>2. <<CorrectReceiveInit(c)>>_vars => SentAll(c)'
  BY SMTT("r10") DEF CorrectReceiveInit, ReceiveInit, SentAll, SendAllFrom
<1>3. ~SentAll(c) => ENABLED <<CorrectReceiveInit(c)>>_vars
  BY ExpandENABLED, SMTT("r10") DEF CorrectReceiveInit, ReceiveInit, vars, SentAll, SendAllFrom
<1>4. Spec => []Inv /\ [][Next]_vars /\ WF_vars(CorrectReceiveInit(c))
  <2>1. Spec => FairIniOp(c) BY FairIniSpec, SMTT("r10")
  <2>. QED BY <2>1, SpecInv, PTL DEF Spec, SafetySpec, FairIniOp
<1>5. Spec => <>[]SentAll(c)
  BY <1>1, <1>2, <1>3, <1>4, PTL
<1>6. FamP(FALSE, c) <=> SentAll(c)
  BY SMTT("r10") DEF FamP
<1>. QED BY <1>5, <1>6, PTL DEF EvAlP

(* ---------------------------------------------------------------------- *)
(* Liveness: combining finitely many "eventually always" facts.            *)
(* ---------------------------------------------------------------------- *)


LEMMA CombBase ==
  ASSUME NEW k
  PROVE  CombP(k, {})
<1>1. \A p \in {} : FamP(k, p) BY SMTT("r10")
<1>. QED BY <1>1, PTL DEF CombP

LEMMA CombStep ==
  ASSUME NEW k, NEW U, NEW y
  PROVE  CombP(k, U) => CombP(k, U \cup {y})
<1>1. ((\A p \in U : FamP(k, p)) /\ FamP(k, y)) => (\A p \in U \cup {y} : FamP(k, p))
  BY SMTT("r10")
<1>2. (\A p \in U \cup {y} : EvAlP(k, p)) => ((\A p \in U : EvAlP(k, p)) /\ EvAlP(k, y))
  BY SMTT("r10")
<1>. QED BY <1>1, <1>2, PTL DEF CombP, EvAlP

LEMMA CombAll ==
  ASSUME NEW k, NEW S, IsFiniteSet(S)
  PROVE  CombP(k, S)
<1>1. FST!IsFiniteSet(S) BY SMTT("r10") DEF FST!IsFiniteSet, IsFiniteSet
<1>2. CombP(k, {}) BY CombBase, SMTT("r10")
<1>3. \A U, y : CombP(k, U) => CombP(k, U \cup {y}) BY CombStep, SMTT("r10")
<1>. QED BY <1>1, <1>2, <1>3, FST!FS_Induction, IsaM("blast")

CorrPairs == {p \in Node \X Node : Correct(p[2])}
CorrSet == {c \in Node : Correct(c)}
AllH == \A p \in CorrPairs : FamP(TRUE, p)
AllCS == \A p \in CorrSet : FamP(FALSE, p)

LEMMA FinCorrPairs == IsFiniteSet(CorrPairs)
<1>1. FST!IsFiniteSet(Node) BY NodeFinite, SMTT("r10") DEF FST!IsFiniteSet, IsFiniteSet
<1>2. FST!IsFiniteSet(Node \X Node) BY <1>1, FST!FS_Product, SMTT("r10")
<1>3. CorrPairs \in SUBSET (Node \X Node) BY SMTT("r10") DEF CorrPairs
<1>4. FST!IsFiniteSet(CorrPairs) BY <1>2, <1>3, FST!FS_Subset, SMTT("r10")
<1>. QED BY <1>4, SMTT("r10") DEF FST!IsFiniteSet, IsFiniteSet

LEMMA FinCorrSet == IsFiniteSet(CorrSet)
<1>1. FST!IsFiniteSet(Node) BY NodeFinite, SMTT("r10") DEF FST!IsFiniteSet, IsFiniteSet
<1>2. CorrSet \in SUBSET Node BY SMTT("r10") DEF CorrSet
<1>3. FST!IsFiniteSet(CorrSet) BY <1>1, <1>2, FST!FS_Subset, SMTT("r10")
<1>. QED BY <1>3, SMTT("r10") DEF FST!IsFiniteSet, IsFiniteSet

LEMMA AllHLive == Spec => <>[]AllH
<1>1. \A p \in CorrPairs : Spec => EvAlP(TRUE, p)
  <2>. SUFFICES ASSUME NEW p \in CorrPairs PROVE Spec => EvAlP(TRUE, p)
    BY SMTT("r10")
  <2>1. PICK x \in Node, c \in Node : p = <<x, c>> /\ Correct(c)
    BY SMTT("r10") DEF CorrPairs
  <2>2. Spec => EvAlP(TRUE, <<x, c>>)
    BY <2>1, RecvLive, SMTT("r10")
  <2>. QED BY <2>1, <2>2, SMTT("r10")
<1>2. Spec => \A p \in CorrPairs : EvAlP(TRUE, p)
  BY <1>1, SMTT("r10")
<1>3. CombP(TRUE, CorrPairs) BY FinCorrPairs, CombAll, SMTT("r10")
<1>. QED BY <1>2, <1>3, PTL DEF CombP, AllH

LEMMA AllCSLive == AllObedientInit => (Spec => <>[]AllCS)
<1>. SUFFICES ASSUME AllObedientInit PROVE Spec => <>[]AllCS
  BY SMTT("r10")
<1>1. \A p \in CorrSet : Spec => EvAlP(FALSE, p)
  <2>. SUFFICES ASSUME NEW c \in CorrSet PROVE Spec => EvAlP(FALSE, c)
    BY SMTT("r10")
  <2>1. c \in Node /\ Correct(c) /\ c \in RcvInit
    BY SMTT("r10") DEF CorrSet, AllObedientInit, Correct, Obedient
  <2>. QED BY <2>1, InitLive, SMTT("r10")
<1>2. Spec => \A p \in CorrSet : EvAlP(FALSE, p)
  BY <1>1, SMTT("r10")
<1>3. CombP(FALSE, CorrSet) BY FinCorrSet, CombAll, SMTT("r10")
<1>. QED BY <1>2, <1>3, PTL DEF CombP, AllCS

(* ---------------------------------------------------------------------- *)
(* Liveness: state-level consequences.                                     *)
(* ---------------------------------------------------------------------- *)

Trigger == \E a \in QuorumA : \A x \in Node : InA(x, a) => SentAll(x)

LEMMA AllHUse ==
  ASSUME AllH, NEW x \in Node, NEW c \in Node, Correct(c), sentMsg[x][c]
  PROVE  rcvMsg[x][c]
<1>1. <<x, c>> \in CorrPairs BY SMTT("r10") DEF CorrPairs
<1>. QED BY <1>1, SMTT("r10") DEF AllH, FamP

LEMMA AllCSUse ==
  ASSUME AllCS, NEW c \in Node, Correct(c)
  PROVE  SentAll(c)
BY SMTT("r10") DEF AllCS, CorrSet, FamP

LEMMA TriggerFromAccept == Inv /\ SomeObedientAccepts => Trigger
<1>. SUFFICES ASSUME Inv, NEW n \in Node, Obedient(n), accept[n] PROVE Trigger
  BY SMTT("r10") DEF SomeObedientAccepts
<1>1. PICK b \in QuorumB : \A x \in Node : InB(x, b) => rcvMsg[x][n]
  BY SMTT("r10") DEF Inv, ObAcc, HasBQuorumRcv
<1>2. PICK a \in QuorumA : \A x \in Node : InA(x, a) => (InB(x, b) /\ Symmetric(x))
  BY QuorumBSub, SMTT("r10")
<1>3. \A x \in Node : InA(x, a) => SentAll(x)
  <2>. SUFFICES ASSUME NEW x \in Node, InA(x, a) PROVE SentAll(x)
    BY SMTT("r10")
  <2>1. InB(x, b) /\ Symmetric(x) BY <1>2, SMTT("r10")
  <2>2. rcvMsg[x][n] BY <1>1, <2>1, SMTT("r10")
  <2>3. sentMsg[x][n] BY <2>2, SMTT("r10") DEF Inv, ObRcv
  <2>. QED BY <2>1, <2>3, SMTT("r10") DEF Inv, SymRow
<1>. QED BY <1>3, SMTT("r10") DEF Trigger

LEMMA TriggerStable == Inv /\ Trigger /\ [Next]_vars => Trigger'
<1>. SUFFICES ASSUME Inv, Trigger, [Next]_vars PROVE Trigger'
  BY SMTT("r10")
<1>1. Mono BY NextStep, SMTT("r10")
<1>2. PICK a \in QuorumA : \A x \in Node : InA(x, a) => SentAll(x) BY SMTT("r10") DEF Trigger
<1>3. \A x \in Node : InA(x, a) => SentAll(x)' BY <1>1, <1>2, SMTT("r10") DEF Mono, SentAll
<1>. QED BY <1>3, SMTT("r10") DEF Trigger

LEMMA TriggerSent == Inv /\ AllH /\ Trigger => AllCS
<1>. SUFFICES ASSUME Inv, AllH, Trigger, NEW c \in Node, Correct(c) PROVE SentAll(c)
  BY SMTT("r10") DEF AllCS, CorrSet, FamP
<1>1. PICK a \in QuorumA : \A x \in Node : InA(x, a) => SentAll(x) BY SMTT("r10") DEF Trigger
<1>2. \A x \in Node : InA(x, a) => rcvMsg[x][c]
  <2>. SUFFICES ASSUME NEW x \in Node, InA(x, a) PROVE rcvMsg[x][c]
    BY SMTT("r10")
  <2>1. sentMsg[x][c] BY <1>1, SMTT("r10") DEF SentAll
  <2>. QED BY <2>1, AllHUse, SMTT("r10")
<1>3. HasAQuorumRcv(c, rcvMsg) BY <1>2, SMTT("r10") DEF HasAQuorumRcv
<1>. QED BY <1>3, SMTT("r10") DEF Inv, CorrA

LEMMA SentAccept == Inv /\ AllH /\ AllCS => AllCorrectAccept
<1>. SUFFICES ASSUME Inv, AllH, AllCS, NEW c \in Node, Correct(c) PROVE accept[c]
  BY SMTT("r10") DEF AllCorrectAccept
<1>1. \A x \in Node : InB(x, GoodB) => rcvMsg[x][c]
  <2>. SUFFICES ASSUME NEW x \in Node, InB(x, GoodB) PROVE rcvMsg[x][c]
    BY SMTT("r10")
  <2>1. Correct(x) BY GoodBProp, SMTT("r10")
  <2>2. SentAll(x) BY <2>1, AllCSUse, SMTT("r10")
  <2>3. sentMsg[x][c] BY <2>2, SMTT("r10") DEF SentAll
  <2>. QED BY <2>3, AllHUse, SMTT("r10")
<1>2. HasBQuorumRcv(c, rcvMsg) BY <1>1, GoodBProp, SMTT("r10") DEF HasBQuorumRcv
<1>. QED BY <1>2, SMTT("r10") DEF Inv, CorrB
\* END AGENT HELPERS

THEOREM Safety == SafetySpec => []Unforgeability
\* BEGIN AGENT PROOF ivy_examples_hybrid_reliable_broadcast_cisa/ivy_examples_hybrid_reliable_broadcast_cisa_Safety.tla
BY InvSpec, InvUnforg, PTL
\* END AGENT PROOF ivy_examples_hybrid_reliable_broadcast_cisa/ivy_examples_hybrid_reliable_broadcast_cisa_Safety.tla

THEOREM CorrectnessLiveness == Spec => Correctness
\* BEGIN AGENT PROOF ivy_examples_hybrid_reliable_broadcast_cisa/ivy_examples_hybrid_reliable_broadcast_cisa_CorrectnessLiveness.tla
<1>1. Spec => []Inv BY SpecInv, SMTT("r10")
<1>2. Spec => <>[]AllH BY AllHLive, SMTT("r10")
<1>3. AllObedientInit => (Spec => <>[]AllCS) BY AllCSLive, SMTT("r10")
<1>4. (Inv /\ AllH /\ AllCS) => SomeCorrectAccepts
  <2>. SUFFICES ASSUME Inv, AllH, AllCS PROVE SomeCorrectAccepts
    BY SMTT("r10")
  <2>1. AllCorrectAccept BY SentAccept, SMTT("r10")
  <2>2. PICK c \in Node : Correct(c) BY SomeCorrect, SMTT("r10")
  <2>. QED BY <2>1, <2>2, SMTT("r10") DEF AllCorrectAccept, SomeCorrectAccepts
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF Correctness
\* END AGENT PROOF ivy_examples_hybrid_reliable_broadcast_cisa/ivy_examples_hybrid_reliable_broadcast_cisa_CorrectnessLiveness.tla

THEOREM RelayLiveness == Spec => Relay
\* BEGIN AGENT PROOF ivy_examples_hybrid_reliable_broadcast_cisa/ivy_examples_hybrid_reliable_broadcast_cisa_RelayLiveness.tla
<1>1. Spec => []Inv BY SpecInv, SMTT("r10")
<1>2. Spec => <>[]AllH BY AllHLive, SMTT("r10")
<1>3. Spec => [][Next]_vars BY PTL DEF Spec, SafetySpec
<1>4. Inv /\ SomeObedientAccepts => Trigger BY TriggerFromAccept, SMTT("r10")
<1>5. Inv /\ Trigger /\ [Next]_vars => Trigger' BY TriggerStable, SMTT("r10")
<1>6. Inv /\ AllH /\ Trigger => AllCorrectAccept BY TriggerSent, SentAccept, SMTT("r10")
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, PTL DEF Relay
\* END AGENT PROOF ivy_examples_hybrid_reliable_broadcast_cisa/ivy_examples_hybrid_reliable_broadcast_cisa_RelayLiveness.tla
====
