---- MODULE BPConProof ----
EXTENDS BPConProofDefs

\* BEGIN AGENT HELPERS

USE DEF Ballot

(***************************************************************************)
(* The individual actions of the next-state relation.                      *)
(***************************************************************************)
AgPhase1b(self, b) ==
  /\ (b > maxBal[self]) /\ (sentMsgs("1a", b) # {})
  /\ maxBal' = [maxBal EXCEPT ![self] = b]
  /\ bmsgs' = (bmsgs \cup {([type |-> "1b", bal |-> b, acc |-> self, m2av |-> 2avSent[self],
                             mbal |-> maxVBal[self], mval |-> maxVVal[self]])})
  /\ UNCHANGED <<maxVBal, maxVVal, 2avSent, knowsSent>>

AgPhase2av(self, b) ==
  /\ /\ maxBal[self] =< b
     /\ \A r \in 2avSent[self] : r.bal < b
  /\ \E m \in {ms \in sentMsgs("1c", b) : KnowsSafeAt(self, b, ms.val)}:
       /\ bmsgs' = (bmsgs \cup {([type |-> "2av", bal |-> b, val |-> m.val, acc |-> self])})
       /\ 2avSent' = [2avSent EXCEPT ![self] = {r \in 2avSent[self] : r.val # m.val}
                                                 \cup {[val |-> m.val, bal |-> b]}]
  /\ maxBal' = [maxBal EXCEPT ![self] = b]
  /\ UNCHANGED <<maxVBal, maxVVal, knowsSent>>

AgPhase2b(self, b) ==
  /\ maxBal[self] =< b
  /\ \E v \in {vv \in Value :
                 \E Q \in ByzQuorum :
                    \A aa \in Q :
                       \E m \in sentMsgs("2av", b) : /\ m.val = vv
                                                     /\ m.acc = aa}:
       /\ bmsgs' = (bmsgs \cup {([type |-> "2b", acc |-> self, bal |-> b, val |-> v])})
       /\ maxVVal' = [maxVVal EXCEPT ![self] = v]
  /\ maxBal' = [maxBal EXCEPT ![self] = b]
  /\ maxVBal' = [maxVBal EXCEPT ![self] = b]
  /\ UNCHANGED <<2avSent, knowsSent>>

AgLearnsSent(self, b) ==
  /\ \E S \in SUBSET sentMsgs("1b", b):
       knowsSent' = [knowsSent EXCEPT ![self] = knowsSent[self] \cup S]
  /\ UNCHANGED <<maxBal, maxVBal, maxVVal, 2avSent, bmsgs>>

AgPhase1a(self) ==
  /\ bmsgs' = (bmsgs \cup {([type |-> "1a", bal |-> self])})
  /\ UNCHANGED << maxBal, maxVBal, maxVVal, 2avSent, knowsSent >>

AgPhase1c(self) ==
  /\ \E S \in SUBSET [type : {"1c"}, bal : {self}, val : Value]:
       bmsgs' = (bmsgs \cup S)
  /\ UNCHANGED << maxBal, maxVBal, maxVVal, 2avSent, knowsSent >>

AgFake(self) ==
  /\ \E m \in { mm \in 1bMessage \cup 2avMessage \cup 2bMessage : mm.acc = self}:
       bmsgs' = (bmsgs \cup {m})
  /\ UNCHANGED << maxBal, maxVBal, maxVVal, 2avSent, knowsSent >>

LEMMA AgNextDef ==
  Next => \/ \E self \in Acceptor : \E b \in Ballot :
               \/ AgPhase1b(self, b)
               \/ AgPhase2av(self, b)
               \/ AgPhase2b(self, b)
               \/ AgLearnsSent(self, b)
          \/ \E self \in Ballot : AgPhase1a(self) \/ AgPhase1c(self)
          \/ \E self \in FakeAcceptor : AgFake(self)
<1>1. ASSUME NEW self \in Acceptor, acceptor(self)
      PROVE  \E b \in Ballot : \/ AgPhase1b(self, b)
                               \/ AgPhase2av(self, b)
                               \/ AgPhase2b(self, b)
                               \/ AgLearnsSent(self, b)
  BY <1>1, ZenonT(60) DEF acceptor, AgPhase1b, AgPhase2av, AgPhase2b, AgLearnsSent
<1>2. ASSUME NEW self \in Ballot, leader(self)
      PROVE  AgPhase1a(self) \/ AgPhase1c(self)
  BY SMTT("r30"), <1>2 DEF leader, AgPhase1a, AgPhase1c
<1>3. ASSUME NEW self \in FakeAcceptor, facceptor(self)
      PROVE  AgFake(self)
  BY SMTT("r30"), <1>3 DEF facceptor, AgFake
<1>4. QED
  BY SMTT("r30"), <1>1, <1>2, <1>3 DEF Next

(***************************************************************************)
(* Facts about MaxBallot.                                                  *)
(***************************************************************************)
LEMMA AgFiniteMax ==
  ASSUME NEW S \in SUBSET Int, IsFiniteSet(S), S # {}
  PROVE  \E mx \in S : \A x \in S : mx >= x
<1> DEFINE Prop(T) == T # {} => \E mx \in T : \A x \in T : mx >= x
<1>1. Prop({})
  BY SMTT("r30")
<1>2. ASSUME NEW T \in SUBSET S, IsFiniteSet(T), Prop(T), NEW y \in S \ T
      PROVE  Prop(T \cup {y})
  <2>1. CASE T = {}
    BY SMTT("r30"), <2>1
  <2>2. CASE T # {}
    <3>1. PICK mx \in T : \A x \in T : mx >= x
      BY SMTT("r30"), <1>2, <2>2
    <3>2. CASE y >= mx
      BY SMTT("r30"), <3>1, <3>2
    <3>3. CASE ~(y >= mx)
      BY SMTT("r30"), <3>1, <3>3
    <3>4. QED
      BY SMTT("r30"), <3>2, <3>3
  <2>3. QED
    BY SMTT("r30"), <2>1, <2>2
<1> HIDE DEF Prop
<1>3. Prop(S)
  BY <1>1, <1>2, FS_Induction, IsaMT("blast", 120)
<1>4. QED
  BY SMTT("r30"), <1>3 DEF Prop

LEMMA AgMaxBallotBound ==
  ASSUME NEW S \in SUBSET Nat,
         NEW n \in Int, n >= -1, \A x \in S : x =< n
  PROVE  MaxBallot(S) =< n /\ MaxBallot(S) \in Nat \cup {-1}
<1>1. CASE S = {}
  BY SMTT("r30"), <1>1 DEF MaxBallot
<1>2. CASE S # {}
  <2>1. n \in Nat
    BY SMTT("r30"), <1>2
  <2>2. IsFiniteSet(S)
    BY SMTT("r30"), <2>1, FS_BoundedSetOfNaturals
  <2>3. \E mx \in S : \A x \in S : mx >= x
    BY SMTT("r30"), <1>2, <2>2, AgFiniteMax
  <2>4. MaxBallot(S) \in S
    BY SMTT("r30"), <1>2, <2>3 DEF MaxBallot
  <2>5. QED
    BY SMTT("r30"), <2>4
<1>3. QED
  BY SMTT("r30"), <1>1, <1>2

LEMMA AgMaxBallotAdd ==
  ASSUME NEW S \in SUBSET Int, NEW b \in Int, \A x \in S : x =< b
  PROVE  MaxBallot(S \cup {b}) = b
<1>1. S \cup {b} # {}
  BY SMTT("r30")
<1>2. \E mx \in S \cup {b} : \A x \in S \cup {b} : mx >= x
  BY SMTT("r30")
<1>3. MaxBallot(S \cup {b}) \in S \cup {b}
      /\ \A x \in S \cup {b} : MaxBallot(S \cup {b}) >= x
  BY SMTT("r30"), <1>1, <1>2 DEF MaxBallot
<1>4. QED
  BY SMTT("r30"), <1>3

(***************************************************************************)
(* Typing of messages in bmsgs.                                            *)
(***************************************************************************)
LEMMA AgMsgTypes ==
  ASSUME TypeOK, NEW m \in bmsgs
  PROVE  /\ m.type \in {"1a", "1b", "1c", "2av", "2b"}
         /\ m.type = "1a" => /\ m = [type |-> "1a", bal |-> m.bal]
                             /\ m.bal \in Ballot
         /\ m.type = "1b" => /\ m \in 1bMessage
                             /\ m.bal \in Ballot
                             /\ m.mbal \in Ballot \cup {-1}
                             /\ m.mval \in Value \cup {None}
                             /\ m.m2av \in SUBSET [val : Value, bal : Ballot]
                             /\ m.acc \in ByzAcceptor
         /\ m.type = "1c" => /\ m = [type |-> "1c", bal |-> m.bal, val |-> m.val]
                             /\ m.bal \in Ballot
                             /\ m.val \in Value
         /\ m.type = "2av" => /\ m = [type |-> "2av", bal |-> m.bal, val |-> m.val, acc |-> m.acc]
                              /\ m.bal \in Ballot
                              /\ m.val \in Value
                              /\ m.acc \in ByzAcceptor
         /\ m.type = "2b" => /\ m = [type |-> "2b", acc |-> m.acc, bal |-> m.bal, val |-> m.val]
                             /\ m.bal \in Ballot
                             /\ m.val \in Value
                             /\ m.acc \in ByzAcceptor
<1>1. m \in BMessage
  BY SMTT("r30") DEF TypeOK
<1>2. CASE m \in 1aMessage
  BY SMTT("r30"), <1>2 DEF 1aMessage
<1>3. CASE m \in 1bMessage
  BY ZenonT(60), <1>3 DEF 1bMessage
<1>4. CASE m \in 1cMessage
  BY SMTT("r30"), <1>4 DEF 1cMessage
<1>5. CASE m \in 2avMessage
  BY SMTT("r30"), <1>5 DEF 2avMessage
<1>6. CASE m \in 2bMessage
  BY SMTT("r30"), <1>6 DEF 2bMessage
<1>7. QED
  BY SMTT("r30"), <1>1, <1>2, <1>3, <1>4, <1>5, <1>6 DEF BMessage

(***************************************************************************)
(* Facts about PmaxBal.                                                    *)
(***************************************************************************)
AgBals(B, a) == {m.bal : m \in {ma \in {mm \in B : mm.type \in {"1b", "2b"}} :
                                   ma.acc = a}}

LEMMA AgPmaxBalDef ==
  PmaxBal = [a \in Acceptor |-> MaxBallot(AgBals(bmsgs, a))]
BY SMTT("r30") DEF PmaxBal, AgBals, 1bOr2bMsgs

LEMMA AgPmaxBalDefPrime ==
  PmaxBal' = [a \in Acceptor |-> MaxBallot(AgBals(bmsgs', a))]
BY SMTT("r30") DEF PmaxBal, AgBals, 1bOr2bMsgs

LEMMA AgBalsNat ==
  ASSUME TypeOK, NEW a
  PROVE  AgBals(bmsgs, a) \subseteq Nat
<1> SUFFICES ASSUME NEW m \in bmsgs, m.type \in {"1b", "2b"}
             PROVE  m.bal \in Nat
  BY SMTT("r30") DEF AgBals
<1> QED
  BY SMTT("r30"), AgMsgTypes DEF Ballot

LEMMA AgPmaxBalBound ==
  ASSUME TypeOK, maxBalInv, NEW a \in Acceptor
  PROVE  PmaxBal[a] =< maxBal[a] /\ PmaxBal[a] \in Nat \cup {-1}
<1>1. PmaxBal[a] = MaxBallot(AgBals(bmsgs, a))
  BY SMTT("r30"), AgPmaxBalDef
<1>2. AgBals(bmsgs, a) \subseteq Nat
  BY SMTT("r30"), AgBalsNat
<1>3. \A x \in AgBals(bmsgs, a) : x =< maxBal[a]
  BY SMTT("r30") DEF AgBals, maxBalInv
<1>4. maxBal[a] \in Int /\ maxBal[a] >= -1
  BY SMTT("r30") DEF TypeOK, Ballot
<1>5. QED
  BY SMTT("r30"), <1>1, <1>2, <1>3, <1>4, AgMaxBallotBound

LEMMA AgPmaxBalUnchanged ==
  ASSUME NEW NM, bmsgs' = bmsgs \cup NM,
         \A m \in NM : m.type \in {"1b", "2b"} => m.acc \notin Acceptor
  PROVE  PmaxBal' = PmaxBal
<1>1. \A a \in Acceptor : AgBals(bmsgs', a) = AgBals(bmsgs, a)
  BY SMTT("r30") DEF AgBals
<1>2. QED
  BY SMTT("r30"), <1>1, AgPmaxBalDef, AgPmaxBalDefPrime

LEMMA AgPmaxBalUpdate ==
  ASSUME TypeOK, maxBalInv,
         NEW self \in Acceptor, NEW b \in Ballot, maxBal[self] =< b,
         NEW m0, m0.type \in {"1b", "2b"}, m0.acc = self, m0.bal = b,
         bmsgs' = bmsgs \cup {m0}
  PROVE  PmaxBal' = [PmaxBal EXCEPT ![self] = b]
<1>1. \A a \in Acceptor \ {self} : AgBals(bmsgs', a) = AgBals(bmsgs, a)
  BY SMTT("r30") DEF AgBals
<1>2. AgBals(bmsgs', self) = AgBals(bmsgs, self) \cup {b}
  BY SMTT("r30") DEF AgBals
<1>3. MaxBallot(AgBals(bmsgs, self) \cup {b}) = b
  <2>1. AgBals(bmsgs, self) \subseteq Int
    BY SMTT("r30"), AgBalsNat
  <2>2. \A x \in AgBals(bmsgs, self) : x =< b
    <3>1. \A x \in AgBals(bmsgs, self) : x =< maxBal[self]
      BY SMTT("r30") DEF AgBals, maxBalInv
    <3>2. maxBal[self] \in Int
      BY SMTT("r30") DEF TypeOK, Ballot
    <3>3. QED
      BY SMTT("r30"), <3>1, <3>2, AgBalsNat DEF Ballot
  <2>3. QED
    BY SMTT("r30"), <2>1, <2>2, AgMaxBallotAdd DEF Ballot
<1>4. QED
  BY SMTT("r30"), <1>1, <1>2, <1>3, AgPmaxBalDef, AgPmaxBalDefPrime

(***************************************************************************)
(* KnowsSafeAt, with the set of known 1b messages as a parameter.          *)
(***************************************************************************)
AgKS(S, b, v) ==
  \/ \E BQ \in ByzQuorum :
       \A a \in BQ : \E m \in S : /\ m.acc = a
                                  /\ m.mbal = -1
  \/ \E c \in 0..(b-1):
       /\ \E BQ \in ByzQuorum :
            \A a \in BQ : \E m \in S : /\ m.acc = a
                                       /\ m.mbal =< c
                                       /\ (m.mbal = c) => (m.mval = v)
       /\ \E WQ \in WeakQuorum :
            \A a \in WQ :
              \E m \in S : /\ m.acc = a
                           /\ \E r \in m.m2av : /\ r.bal >= c
                                                /\ r.val = v

LEMMA AgKSDef ==
  ASSUME NEW ac, NEW b, NEW v
  PROVE  KnowsSafeAt(ac, b, v) <=> AgKS({m \in knowsSent[ac] : m.bal = b}, b, v)
BY SMTT("r30") DEF KnowsSafeAt, AgKS

LEMMA AgKSDefPrime ==
  ASSUME NEW ac, NEW b, NEW v
  PROVE  KnowsSafeAt(ac, b, v)' <=> AgKS({m \in knowsSent'[ac] : m.bal = b}, b, v)
BY SMTT("r30") DEF KnowsSafeAt, AgKS

LEMMA AgKSMono ==
  ASSUME NEW S1, NEW S2, S1 \subseteq S2, NEW b, NEW v, AgKS(S1, b, v)
  PROVE  AgKS(S2, b, v)
<1>1. CASE \E BQ \in ByzQuorum :
             \A a \in BQ : \E m \in S1 : /\ m.acc = a
                                         /\ m.mbal = -1
  BY SMTT("r30"), <1>1 DEF AgKS
<1>2. CASE \E c \in 0..(b-1):
             /\ \E BQ \in ByzQuorum :
                  \A a \in BQ : \E m \in S1 : /\ m.acc = a
                                              /\ m.mbal =< c
                                              /\ (m.mbal = c) => (m.mval = v)
             /\ \E WQ \in WeakQuorum :
                  \A a \in WQ :
                    \E m \in S1 : /\ m.acc = a
                                  /\ \E r \in m.m2av : /\ r.bal >= c
                                                       /\ r.val = v
  <2>1. PICK c \in 0..(b-1):
             /\ \E BQ \in ByzQuorum :
                  \A a \in BQ : \E m \in S1 : /\ m.acc = a
                                              /\ m.mbal =< c
                                              /\ (m.mbal = c) => (m.mval = v)
             /\ \E WQ \in WeakQuorum :
                  \A a \in WQ :
                    \E m \in S1 : /\ m.acc = a
                                  /\ \E r \in m.m2av : /\ r.bal >= c
                                                       /\ r.val = v
    BY SMTT("r30"), <1>2
  <2>2. \E BQ \in ByzQuorum :
             \A a \in BQ : \E m \in S2 : /\ m.acc = a
                                         /\ m.mbal =< c
                                         /\ (m.mbal = c) => (m.mval = v)
    BY SMTT("r30"), <2>1
  <2>3. \E WQ \in WeakQuorum :
             \A a \in WQ :
               \E m \in S2 : /\ m.acc = a
                             /\ \E r \in m.m2av : /\ r.bal >= c
                                                  /\ r.val = v
    BY SMTT("r30"), <2>1
  <2>4. QED
    BY SMTT("r30"), <2>2, <2>3 DEF AgKS
<1>3. QED
  BY SMTT("r30"), <1>1, <1>2 DEF AgKS

(***************************************************************************)
(* Facts about msgs.                                                       *)
(***************************************************************************)
LEMMA AgMsgsMono ==
  ASSUME bmsgs \subseteq bmsgs',
         \A a \in Acceptor : knowsSent[a] \subseteq knowsSent'[a]
  PROVE  msgs \subseteq msgs'
<1>1. msgsOfType("1a") \subseteq msgsOfType("1a")'
  BY SMTT("r30") DEF msgsOfType
<1>2. 1bmsgs \subseteq 1bmsgs'
  BY SMTT("r30") DEF 1bmsgs, acceptorMsgsOfType, msgsOfType
<1>3. 1cmsgs \subseteq 1cmsgs'
  <2>1. ASSUME NEW a \in Acceptor, NEW b, NEW v, KnowsSafeAt(a, b, v)
        PROVE  KnowsSafeAt(a, b, v)'
    <3>1. {m \in knowsSent[a] : m.bal = b} \subseteq {m \in knowsSent'[a] : m.bal = b}
      BY SMTT("r30")
    <3>2. QED
      BY ZenonT(60), <2>1, <3>1, AgKSDef, AgKSDefPrime, AgKSMono
  <2>2. QED
    BY SMTT("r30"), <2>1 DEF 1cmsgs, msgsOfType
<1>4. 2amsgs \subseteq 2amsgs'
  BY SMTT("r30") DEF 2amsgs, acceptorMsgsOfType, msgsOfType
<1>5. acceptorMsgsOfType("2b") \subseteq acceptorMsgsOfType("2b")'
  BY SMTT("r30") DEF acceptorMsgsOfType, msgsOfType
<1>6. QED
  BY SMTT("r30"), <1>1, <1>2, <1>3, <1>4, <1>5 DEF msgs

LEMMA AgAddType ==
  ASSUME NEW NM, bmsgs' = bmsgs \cup NM, NEW t, \A m \in NM : m.type # t
  PROVE  /\ msgsOfType(t)' = msgsOfType(t)
         /\ acceptorMsgsOfType(t)' = acceptorMsgsOfType(t)
BY SMTT("r30") DEF msgsOfType, acceptorMsgsOfType

LEMMA AgAddAcc ==
  ASSUME NEW NM, bmsgs' = bmsgs \cup NM, NEW t,
         \A m \in NM : m.type = t => m.acc \notin Acceptor
  PROVE  acceptorMsgsOfType(t)' = acceptorMsgsOfType(t)
BY SMTT("r30") DEF msgsOfType, acceptorMsgsOfType

LEMMA AgAddTypeIn ==
  ASSUME NEW m0, bmsgs' = bmsgs \cup {m0}, NEW t, m0.type = t
  PROVE  /\ msgsOfType(t)' = msgsOfType(t) \cup {m0}
         /\ m0.acc \in Acceptor =>
               acceptorMsgsOfType(t)' = acceptorMsgsOfType(t) \cup {m0}
BY SMTT("r30") DEF msgsOfType, acceptorMsgsOfType

LEMMA Ag1bmsgsSame ==
  ASSUME acceptorMsgsOfType("1b")' = acceptorMsgsOfType("1b")
  PROVE  1bmsgs' = 1bmsgs
BY SMTT("r30") DEF 1bmsgs

LEMMA Ag1bmsgsAdd ==
  ASSUME NEW m0, acceptorMsgsOfType("1b")' = acceptorMsgsOfType("1b") \cup {m0}
  PROVE  1bmsgs' = 1bmsgs \cup {1bRestrict(m0)}
BY SMTT("r30") DEF 1bmsgs

LEMMA Ag2amsgsSame ==
  ASSUME acceptorMsgsOfType("2av")' = acceptorMsgsOfType("2av")
  PROVE  2amsgs' = 2amsgs
BY SMTT("r30") DEF 2amsgs

LEMMA Ag2amsgsMono ==
  ASSUME acceptorMsgsOfType("2av") \subseteq acceptorMsgsOfType("2av")'
  PROVE  2amsgs \subseteq 2amsgs'
BY SMTT("r30") DEF 2amsgs

LEMMA AgKSSame ==
  ASSUME knowsSent' = knowsSent, NEW a, NEW bb, NEW vv
  PROVE  KnowsSafeAt(a, bb, vv)' <=> KnowsSafeAt(a, bb, vv)
BY SMTT("r30"), AgKSDef, AgKSDefPrime

LEMMA AgKSMonoPrime ==
  ASSUME NEW a, NEW bb, NEW vv, knowsSent[a] \subseteq knowsSent'[a],
         KnowsSafeAt(a, bb, vv)
  PROVE  KnowsSafeAt(a, bb, vv)'
<1>1. {m \in knowsSent[a] : m.bal = bb} \subseteq {m \in knowsSent'[a] : m.bal = bb}
  BY SMTT("r30")
<1>2. AgKS({m \in knowsSent[a] : m.bal = bb}, bb, vv)
  BY SMTT("r30"), AgKSDef
<1>3. AgKS({m \in knowsSent'[a] : m.bal = bb}, bb, vv)
  BY SMTT("r30"), <1>1, <1>2, AgKSMono
<1>4. QED
  BY SMTT("r30"), <1>3, AgKSDefPrime

LEMMA Ag1cmsgsSame ==
  ASSUME msgsOfType("1c")' = msgsOfType("1c"), knowsSent' = knowsSent
  PROVE  1cmsgs' = 1cmsgs
<1>1. \A a, bb, vv : KnowsSafeAt(a, bb, vv)' <=> KnowsSafeAt(a, bb, vv)
  BY SMTT("r30"), AgKSSame
<1>2. QED
  BY SMTT("r30"), <1>1 DEF 1cmsgs

LEMMA Ag1cMono ==
  ASSUME msgsOfType("1c") \subseteq msgsOfType("1c")',
         \A a \in Acceptor : knowsSent[a] \subseteq knowsSent'[a]
  PROVE  1cmsgs \subseteq 1cmsgs'
<1>1. \A a \in Acceptor : \A bb, vv : KnowsSafeAt(a, bb, vv) => KnowsSafeAt(a, bb, vv)'
  BY SMTT("r30"), AgKSMonoPrime
<1>2. QED
  BY SMTT("r30"), <1>1 DEF 1cmsgs

LEMMA AgMsgs1b ==
  ASSUME NEW m \in msgs, m.type = "1b"
  PROVE  m \in 1bmsgs
BY SMTT("r30") DEF msgs, msgsOfType, 1cmsgs, 2amsgs, acceptorMsgsOfType

LEMMA AgMsgs2a ==
  ASSUME NEW m \in msgs, m.type = "2a"
  PROVE  m \in 2amsgs
BY SMTT("r30") DEF msgs, msgsOfType, 1bmsgs, 1bRestrict, 1cmsgs, acceptorMsgsOfType

LEMMA Ag1bRestrictIn ==
  ASSUME NEW mk \in bmsgs, mk.type = "1b", mk.acc \in Acceptor
  PROVE  /\ 1bRestrict(mk) \in msgs
         /\ 1bRestrict(mk).type = "1b"
         /\ 1bRestrict(mk).acc = mk.acc
         /\ 1bRestrict(mk).bal = mk.bal
         /\ 1bRestrict(mk).mbal = mk.mbal
         /\ 1bRestrict(mk).mval = mk.mval
<1>1. 1bRestrict(mk) \in 1bmsgs
  BY SMTT("r30") DEF 1bmsgs, acceptorMsgsOfType, msgsOfType
<1>2. QED
  BY SMTT("r30"), <1>1 DEF msgs, 1bRestrict

LEMMA Ag1bUnique ==
  ASSUME TypeOK, 1bInv2,
         NEW m \in msgs, m.type = "1b",
         NEW mk \in bmsgs, mk.type = "1b", mk.acc = m.acc, mk.bal = m.bal
  PROVE  /\ m.mbal = mk.mbal
         /\ m.mval = mk.mval
         /\ m.acc \in Acceptor
<1>1. m \in 1bmsgs
  BY SMTT("r30"), AgMsgs1b
<1>2. PICK m0 \in acceptorMsgsOfType("1b") : m = 1bRestrict(m0)
  BY SMTT("r30"), <1>1 DEF 1bmsgs
<1>3. /\ m0 \in bmsgs
      /\ m0.type = "1b"
      /\ m0.acc \in Acceptor
  BY SMTT("r30"), <1>2 DEF acceptorMsgsOfType, msgsOfType
<1>4. /\ m.acc = m0.acc
      /\ m.bal = m0.bal
      /\ m.mbal = m0.mbal
      /\ m.mval = m0.mval
  BY SMTT("r30"), <1>2 DEF 1bRestrict
<1>5. m0 = mk
  BY SMTT("r30"), <1>3, <1>4 DEF 1bInv2
<1>6. QED
  BY SMTT("r30"), <1>3, <1>4, <1>5

LEMMA AgQuorum ==
  ASSUME NEW BQ \in ByzQuorum
  PROVE  /\ BQ \cap Acceptor \in Quorum
         /\ BQ \cap Acceptor \subseteq BQ
BY SMTT("r30") DEF Quorum

LEMMA AgShowsSafe ==
  ASSUME TypeOK, 1bInv1, 1bInv2,
         NEW b \in Ballot, NEW v \in Value,
         NEW SK \in SUBSET msgsOfType("1b"), \A m \in SK : m.bal = b,
         AgKS(SK, b, v)
  PROVE  \E Q \in Quorum : P!ShowsSafeAt(Q, b, v)
<1>1. \A mk \in SK : /\ mk \in bmsgs
                     /\ mk.type = "1b"
                     /\ mk.bal = b
  BY SMTT("r30") DEF msgsOfType
<1>2. ASSUME NEW m \in msgs, m.type = "1b", m.bal = b,
             NEW mk \in SK, mk.acc = m.acc
      PROVE  /\ m.mbal = mk.mbal
             /\ m.mval = mk.mval
  BY SMTT("r30"), <1>1, <1>2, Ag1bUnique
<1>3. ASSUME NEW mk \in SK, mk.acc \in Acceptor
      PROVE  \E m \in P!sentMsgs("1b", b) : m.acc = mk.acc
  <2>1. /\ 1bRestrict(mk) \in msgs
        /\ 1bRestrict(mk).type = "1b"
        /\ 1bRestrict(mk).acc = mk.acc
        /\ 1bRestrict(mk).bal = b
    BY SMTT("r30"), <1>1, <1>3, Ag1bRestrictIn
  <2>2. QED
    BY SMTT("r30"), <2>1 DEF P!sentMsgs
<1>4. ASSUME NEW BQ \in ByzQuorum,
             \A a \in BQ : \E mk \in SK : mk.acc = a
      PROVE  \A a \in BQ \cap Acceptor :
                \E m \in {mm \in P!sentMsgs("1b", b) : mm.acc \in BQ \cap Acceptor} :
                   m.acc = a
  BY SMTT("r30"), <1>3, <1>4
<1>5. \A m \in P!sentMsgs("1b", b) : m \in msgs /\ m.type = "1b" /\ m.bal = b
  BY SMTT("r30") DEF P!sentMsgs
<1>6. CASE \E BQ \in ByzQuorum :
             \A a \in BQ : \E m \in SK : /\ m.acc = a
                                         /\ m.mbal = -1
  <2>1. PICK BQ \in ByzQuorum :
             \A a \in BQ : \E m \in SK : /\ m.acc = a
                                         /\ m.mbal = -1
    BY SMTT("r30"), <1>6
  <2> DEFINE Q == BQ \cap Acceptor
  <2> DEFINE Q1b == {m \in P!sentMsgs("1b", b) : m.acc \in Q}
  <2>2. Q \in Quorum
    BY SMTT("r30"), AgQuorum
  <2>3. \A a \in Q : \E m \in Q1b : m.acc = a
    BY SMTT("r30"), <2>1, <1>4
  <2>4. \A m \in Q1b : m.mbal = -1
    <3> SUFFICES ASSUME NEW m \in Q1b
                 PROVE  m.mbal = -1
      BY SMTT("r30")
    <3>1. m \in msgs /\ m.type = "1b" /\ m.bal = b /\ m.acc \in BQ
      BY SMTT("r30"), <1>5
    <3>2. PICK mk \in SK : mk.acc = m.acc /\ mk.mbal = -1
      BY SMTT("r30"), <2>1, <3>1
    <3>3. QED
      BY SMTT("r30"), <3>1, <3>2, <1>2
  <2>5. P!ShowsSafeAt(Q, b, v)
    BY SMTT("r30"), <2>3, <2>4 DEF P!ShowsSafeAt
  <2>6. QED
    BY SMTT("r30"), <2>2, <2>5
<1>7. CASE \E c \in 0..(b-1):
             /\ \E BQ \in ByzQuorum :
                  \A a \in BQ : \E m \in SK : /\ m.acc = a
                                              /\ m.mbal =< c
                                              /\ (m.mbal = c) => (m.mval = v)
             /\ \E WQ \in WeakQuorum :
                  \A a \in WQ :
                    \E m \in SK : /\ m.acc = a
                                  /\ \E r \in m.m2av : /\ r.bal >= c
                                                       /\ r.val = v
  <2>1. PICK c \in 0..(b-1), BQ \in ByzQuorum, WQ \in WeakQuorum :
             /\ \A a \in BQ : \E m \in SK : /\ m.acc = a
                                            /\ m.mbal =< c
                                            /\ (m.mbal = c) => (m.mval = v)
             /\ \A a \in WQ :
                  \E m \in SK : /\ m.acc = a
                                /\ \E r \in m.m2av : /\ r.bal >= c
                                                     /\ r.val = v
    BY SMTT("r30"), <1>7
  <2> DEFINE Q == BQ \cap Acceptor
  <2> DEFINE Q1b == {m \in P!sentMsgs("1b", b) : m.acc \in Q}
  <2>2. Q \in Quorum
    BY SMTT("r30"), AgQuorum
  <2>3. \A a \in Q : \E m \in Q1b : m.acc = a
    BY SMTT("r30"), <2>1, <1>4
  <2>4. PICK a0 \in WQ : a0 \in Acceptor
    BY SMTT("r30"), BQA
  <2>5. PICK mw \in SK : /\ mw.acc = a0
                         /\ \E r \in mw.m2av : /\ r.bal >= c
                                               /\ r.val = v
    BY SMTT("r30"), <2>1, <2>4
  <2>6. PICK r \in mw.m2av : /\ r.bal >= c
                             /\ r.val = v
    BY SMTT("r30"), <2>5
  <2>7. r.bal \in Nat
    BY SMTT("r30"), <2>5, <2>6, <1>1, AgMsgTypes DEF Ballot
  <2> DEFINE m1c == [type |-> "1c", bal |-> r.bal, val |-> v]
  <2>8. m1c \in msgs
    BY SMTT("r30"), <2>4, <2>5, <2>6, <1>1 DEF 1bInv1
  <2>9. m1c = [type |-> "1c", bal |-> m1c.bal, val |-> v]
    BY SMTT("r30")
  <2>10. ASSUME NEW m \in Q1b
         PROVE  /\ m1c.bal \geq m.mbal
                /\ (m1c.bal = m.mbal) => (m.mval = v)
    <3>1. m \in msgs /\ m.type = "1b" /\ m.bal = b /\ m.acc \in BQ
      BY SMTT("r30"), <1>5
    <3>2. PICK mk \in SK : /\ mk.acc = m.acc
                           /\ mk.mbal =< c
                           /\ (mk.mbal = c) => (mk.mval = v)
      BY SMTT("r30"), <2>1, <3>1
    <3>3. m.mbal = mk.mbal /\ m.mval = mk.mval
      BY SMTT("r30"), <3>1, <3>2, <1>2
    <3>4. mk.mbal \in Nat \cup {-1}
      BY SMTT("r30"), <1>1, AgMsgTypes DEF Ballot
    <3>5. c \in Nat
      BY SMTT("r30")
    <3>6. QED
      BY SMTT("r30"), <2>6, <2>7, <3>2, <3>3, <3>4, <3>5
  <2>11. P!ShowsSafeAt(Q, b, v)
    BY SMTT("r30"), <2>3, <2>8, <2>9, <2>10 DEF P!ShowsSafeAt
  <2>12. QED
    BY SMTT("r30"), <2>2, <2>11
<1>8. QED
  BY SMTT("r30"), <1>6, <1>7 DEF AgKS

(***************************************************************************)
(* Invariance of Inv.                                                      *)
(***************************************************************************)
LEMMA AgFiniteAdd ==
  ASSUME bmsgsFinite, NEW NM, bmsgs' = bmsgs \cup NM,
         IsFiniteSet({m \in NM : m.type \in {"1b", "2b"}})
  PROVE  bmsgsFinite'
<1>1. 1bOr2bMsgs' = 1bOr2bMsgs \cup {m \in NM : m.type \in {"1b", "2b"}}
  BY SMTT("r30") DEF 1bOr2bMsgs
<1>2. IsFiniteSet(1bOr2bMsgs \cup {m \in NM : m.type \in {"1b", "2b"}})
  BY SMTT("r30"), FS_Union DEF bmsgsFinite
<1>3. QED
  BY SMTT("r30"), <1>1, <1>2 DEF bmsgsFinite

LEMMA AgFiniteAdd1 ==
  ASSUME bmsgsFinite, NEW m0, bmsgs' = bmsgs \cup {m0}
  PROVE  bmsgsFinite'
<1>1. IsFiniteSet({m0})
  BY SMTT("r30"), FS_Singleton
<1>2. {m \in {m0} : m.type \in {"1b", "2b"}} \subseteq {m0}
  BY SMTT("r30")
<1>3. IsFiniteSet({m \in {m0} : m.type \in {"1b", "2b"}})
  BY SMTT("r30"), <1>1, <1>2, FS_Subset
<1>4. QED
  BY SMTT("r30"), <1>3, AgFiniteAdd

LEMMA AgInit ==
  Init => Inv
<1> SUFFICES ASSUME Init PROVE Inv
  BY SMTT("r30")
<1>1. TypeOK
  BY SMTT("r30") DEF Init, TypeOK
<1>2. bmsgsFinite
  <2>1. 1bOr2bMsgs = {}
    BY SMTT("r30") DEF Init, 1bOr2bMsgs
  <2>2. QED
    BY SMTT("r30"), <2>1, FS_EmptySet DEF bmsgsFinite
<1>3. /\ 1bInv1 /\ 1bInv2 /\ maxBalInv /\ 2avInv1 /\ 2avInv2 /\ 2avInv3
  BY SMTT("r30") DEF Init, 1bInv1, 1bInv2, maxBalInv, 2avInv1, 2avInv2, 2avInv3
<1>4. accInv /\ knowsSentInv
  BY SMTT("r30") DEF Init, accInv, knowsSentInv
<1>5. QED
  BY SMTT("r30"), <1>1, <1>2, <1>3, <1>4 DEF Inv

LEMMA AgInvPhase1b ==
  ASSUME Inv, NEW self \in Acceptor, NEW b \in Ballot, AgPhase1b(self, b)
  PROVE  Inv'
<1> DEFINE m1b == [type |-> "1b", bal |-> b, acc |-> self, m2av |-> 2avSent[self],
                   mbal |-> maxVBal[self], mval |-> maxVVal[self]]
<1>1. /\ b > maxBal[self]
      /\ maxBal' = [maxBal EXCEPT ![self] = b]
      /\ bmsgs' = bmsgs \cup {m1b}
      /\ maxVBal' = maxVBal
      /\ maxVVal' = maxVVal
      /\ 2avSent' = 2avSent
      /\ knowsSent' = knowsSent
  BY SMTT("r30") DEF AgPhase1b
<1>2. TypeOK
  BY SMTT("r30") DEF Inv
<1>3. msgs \subseteq msgs'
  BY SMTT("r30"), <1>1, AgMsgsMono
<1>4. \A a \in Acceptor : maxBal[a] =< maxBal'[a] /\ maxBal'[a] \in Ballot \cup {-1}
  BY SMTT("r30"), <1>1, <1>2 DEF TypeOK, Ballot
<1>5. TypeOK'
  <2>0. /\ maxVBal[self] \in Ballot \cup {-1}
        /\ maxVVal[self] \in Value \cup {None}
        /\ 2avSent[self] \in SUBSET [val : Value, bal : Ballot]
        /\ self \in ByzAcceptor
    BY SMTT("r30"), <1>2 DEF TypeOK, ByzAcceptor
  <2>1. m1b \in 1bMessage
    BY ZenonT(60), <2>0 DEF 1bMessage
  <2>2. QED
    BY SMTT("r30"), <1>1, <1>2, <1>4, <2>1 DEF TypeOK, BMessage
<1>6. bmsgsFinite'
  BY SMTT("r30"), <1>1, AgFiniteAdd1 DEF Inv
<1>7. 1bInv1'
  BY SMTT("r30"), <1>1, <1>3 DEF Inv, 1bInv1, accInv
<1>8. 1bInv2'
  <2>1. \A m \in bmsgs : m.type = "1b" /\ m.acc = self => m.bal # b
    <3> SUFFICES ASSUME NEW m \in bmsgs, m.type = "1b", m.acc = self
                 PROVE  m.bal # b
      BY SMTT("r30")
    <3>1. m.bal =< maxBal[self]
      BY SMTT("r30") DEF Inv, maxBalInv
    <3>2. maxBal[self] \in Int
      BY SMTT("r30"), <1>2 DEF TypeOK
    <3>3. QED
      BY SMTT("r30"), <1>1, <3>1, <3>2
  <2>2. QED
    BY SMTT("r30"), <1>1, <2>1 DEF Inv, 1bInv2
<1>9. maxBalInv'
  <2> SUFFICES ASSUME NEW m \in bmsgs', m.type \in {"1b", "2av", "2b"}, m.acc \in Acceptor
               PROVE  m.bal =< maxBal'[m.acc]
    BY SMTT("r30") DEF maxBalInv
  <2>1. CASE m = m1b
    <3>1. maxBal'[self] = b
      BY SMTT("r30"), <1>1, <1>2 DEF TypeOK
    <3>2. QED
      BY SMTT("r30"), <2>1, <3>1
  <2>2. CASE m \in bmsgs
    <3>1. m.bal =< maxBal[m.acc] /\ m.bal \in Nat
      BY SMTT("r30"), <2>2, <1>2, AgMsgTypes DEF Inv, maxBalInv
    <3>2. maxBal[m.acc] =< maxBal'[m.acc] /\ maxBal'[m.acc] \in Int /\ maxBal[m.acc] \in Int
      BY SMTT("r30"), <1>2, <1>4 DEF TypeOK
    <3>3. QED
      BY SMTT("r30"), <3>1, <3>2
  <2>3. QED
    BY SMTT("r30"), <1>1, <2>1, <2>2
<1>10. 2avInv1' /\ 2avInv2'
  BY SMTT("r30"), <1>1 DEF Inv, 2avInv1, 2avInv2
<1>11. 2avInv3'
  BY SMTT("r30"), <1>1, <1>3 DEF Inv, 2avInv3
<1>12. accInv'
  BY SMTT("r30"), <1>1, <1>2, <1>3, <1>4 DEF Inv, accInv, TypeOK, Ballot
<1>13. knowsSentInv'
  BY SMTT("r30"), <1>1 DEF Inv, knowsSentInv, msgsOfType
<1>14. QED
  BY SMTT("r30"), <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13 DEF Inv

LEMMA AgInvPhase2av ==
  ASSUME Inv, NEW self \in Acceptor, NEW b \in Ballot, AgPhase2av(self, b)
  PROVE  Inv'
<1>1. PICK mc \in {ms \in sentMsgs("1c", b) : KnowsSafeAt(self, b, ms.val)} :
         /\ bmsgs' = bmsgs \cup {[type |-> "2av", bal |-> b, val |-> mc.val, acc |-> self]}
         /\ 2avSent' = [2avSent EXCEPT ![self] = {r \in 2avSent[self] : r.val # mc.val}
                                                   \cup {[val |-> mc.val, bal |-> b]}]
  BY SMTT("r30") DEF AgPhase2av
<1> DEFINE v == mc.val
<1> DEFINE m2av == [type |-> "2av", bal |-> b, val |-> v, acc |-> self]
<1>2. /\ maxBal[self] =< b
      /\ \A r \in 2avSent[self] : r.bal < b
      /\ maxBal' = [maxBal EXCEPT ![self] = b]
      /\ maxVBal' = maxVBal
      /\ maxVVal' = maxVVal
      /\ knowsSent' = knowsSent
  BY SMTT("r30") DEF AgPhase2av
<1>3. TypeOK
  BY SMTT("r30") DEF Inv
<1>4. mc \in bmsgs /\ mc.type = "1c" /\ mc.bal = b /\ KnowsSafeAt(self, b, v)
  BY SMTT("r30"), <1>1 DEF sentMsgs
<1>5. mc = [type |-> "1c", bal |-> b, val |-> v] /\ v \in Value
  BY SMTT("r30"), <1>3, <1>4, AgMsgTypes
<1>6. [type |-> "1c", bal |-> b, val |-> v] \in msgs
  <2>1. mc \in 1cmsgs
    BY SMTT("r30"), <1>4 DEF 1cmsgs, msgsOfType
  <2>2. QED
    BY SMTT("r30"), <2>1, <1>5 DEF msgs
<1>7. msgs \subseteq msgs'
  BY SMTT("r30"), <1>1, <1>2, AgMsgsMono
<1>8. \A a \in Acceptor : maxBal[a] =< maxBal'[a] /\ maxBal'[a] \in Ballot \cup {-1}
  BY SMTT("r30"), <1>2, <1>3 DEF TypeOK, Ballot
<1>9. TypeOK'
  <2>1. m2av \in 2avMessage
    BY SMTT("r30"), <1>5 DEF 2avMessage, ByzAcceptor
  <2>2. 2avSent'[self] \in SUBSET [val : Value, bal : Ballot]
    BY SMTT("r30"), <1>1, <1>3, <1>5 DEF TypeOK
  <2>3. 2avSent' \in [Acceptor -> SUBSET [val : Value, bal : Ballot]]
    BY SMTT("r30"), <1>1, <1>3, <2>2 DEF TypeOK
  <2>4. QED
    BY SMTT("r30"), <1>1, <1>2, <1>3, <1>8, <2>1, <2>3 DEF TypeOK, BMessage
<1>10. bmsgsFinite'
  BY SMTT("r30"), <1>1, AgFiniteAdd1 DEF Inv
<1>11. 1bInv1' /\ 1bInv2'
  BY SMTT("r30"), <1>1, <1>7 DEF Inv, 1bInv1, 1bInv2
<1>12. maxBalInv'
  <2> SUFFICES ASSUME NEW m \in bmsgs', m.type \in {"1b", "2av", "2b"}, m.acc \in Acceptor
               PROVE  m.bal =< maxBal'[m.acc]
    BY SMTT("r30") DEF maxBalInv
  <2>1. CASE m = m2av
    <3>1. maxBal'[self] = b
      BY SMTT("r30"), <1>2, <1>3 DEF TypeOK
    <3>2. QED
      BY SMTT("r30"), <2>1, <3>1
  <2>2. CASE m \in bmsgs
    <3>1. m.bal =< maxBal[m.acc] /\ m.bal \in Nat
      BY SMTT("r30"), <2>2, <1>3, AgMsgTypes DEF Inv, maxBalInv
    <3>2. maxBal[m.acc] =< maxBal'[m.acc] /\ maxBal'[m.acc] \in Int /\ maxBal[m.acc] \in Int
      BY SMTT("r30"), <1>3, <1>8 DEF TypeOK
    <3>3. QED
      BY SMTT("r30"), <3>1, <3>2
  <2>3. QED
    BY SMTT("r30"), <1>1, <2>1, <2>2
<1>13. 2avInv1'
  <2>1. \A m \in bmsgs : m.type = "2av" /\ m.acc = self => m.bal # b
    <3> SUFFICES ASSUME NEW m \in bmsgs, m.type = "2av", m.acc = self
                 PROVE  m.bal # b
      BY SMTT("r30")
    <3>1. PICK r \in 2avSent[self] : r.val = m.val /\ r.bal >= m.bal
      BY SMTT("r30") DEF Inv, 2avInv2
    <3>2. r.bal < b /\ r.bal \in Nat /\ m.bal \in Nat
      BY SMTT("r30"), <1>2, <1>3, AgMsgTypes DEF TypeOK, Ballot
    <3>3. QED
      BY SMTT("r30"), <3>1, <3>2
  <2>2. QED
    BY SMTT("r30"), <1>1, <2>1 DEF Inv, 2avInv1
<1>14. 2avInv2'
  <2> SUFFICES ASSUME NEW m \in bmsgs', m.type = "2av", m.acc \in Acceptor
               PROVE  \E r \in 2avSent'[m.acc] : /\ r.val = m.val
                                                 /\ r.bal >= m.bal
    BY SMTT("r30") DEF 2avInv2
  <2>1. CASE m = m2av
    BY SMTT("r30"), <1>1, <1>3, <2>1 DEF TypeOK, Ballot
  <2>2. CASE m # m2av /\ m.acc # self
    <3>1. m \in bmsgs
      BY SMTT("r30"), <1>1, <2>2
    <3>2. 2avSent'[m.acc] = 2avSent[m.acc]
      BY SMTT("r30"), <1>1, <1>3, <2>2 DEF TypeOK
    <3>3. QED
      BY SMTT("r30"), <3>1, <3>2 DEF Inv, 2avInv2
  <2>3. CASE m # m2av /\ m.acc = self
    <3>1. m \in bmsgs
      BY SMTT("r30"), <1>1, <2>3
    <3>2. PICK r \in 2avSent[self] : r.val = m.val /\ r.bal >= m.bal
      BY SMTT("r30"), <2>3, <3>1 DEF Inv, 2avInv2
    <3>3. CASE r.val # v
      <4>1. r \in 2avSent'[self]
        BY SMTT("r30"), <1>1, <1>3, <3>3 DEF TypeOK
      <4>2. QED
        BY SMTT("r30"), <2>3, <3>2, <4>1
    <3>4. CASE r.val = v
      <4>1. [val |-> v, bal |-> b] \in 2avSent'[self]
        BY SMTT("r30"), <1>1, <1>3 DEF TypeOK
      <4>2. r.bal < b /\ r.bal \in Nat /\ m.bal \in Nat
        BY SMTT("r30"), <1>2, <1>3, <3>1, <2>3, AgMsgTypes DEF TypeOK, Ballot
      <4>3. QED
        BY SMTT("r30"), <2>3, <3>2, <3>4, <4>1, <4>2
    <3>5. QED
      BY SMTT("r30"), <3>3, <3>4
  <2>4. QED
    BY SMTT("r30"), <2>1, <2>2, <2>3
<1>15. 2avInv3'
  BY SMTT("r30"), <1>1, <1>6, <1>7 DEF Inv, 2avInv3
<1>16. accInv'
  <2> SUFFICES ASSUME NEW a \in Acceptor, NEW r \in 2avSent'[a]
               PROVE  /\ r.bal =< maxBal'[a]
                      /\ [type |-> "1c", bal |-> r.bal, val |-> r.val] \in msgs'
    BY SMTT("r30") DEF accInv
  <2>1. CASE a # self
    <3>1. r \in 2avSent[a] /\ maxBal'[a] = maxBal[a]
      BY SMTT("r30"), <1>1, <1>2, <1>3, <2>1 DEF TypeOK
    <3>2. QED
      BY SMTT("r30"), <3>1, <1>7 DEF Inv, accInv
  <2>2. CASE a = self /\ r = [val |-> v, bal |-> b]
    <3>1. maxBal'[self] = b
      BY SMTT("r30"), <1>2, <1>3 DEF TypeOK
    <3>2. QED
      BY SMTT("r30"), <2>2, <3>1, <1>6, <1>7
  <2>3. CASE a = self /\ r # [val |-> v, bal |-> b]
    <3>1. r \in 2avSent[self]
      BY SMTT("r30"), <1>1, <1>3, <2>3 DEF TypeOK
    <3>2. r.bal =< maxBal[self] /\ r.bal \in Nat
      BY SMTT("r30"), <3>1, <1>3 DEF Inv, accInv, TypeOK, Ballot
    <3>3. maxBal'[self] = b
      BY SMTT("r30"), <1>2, <1>3 DEF TypeOK
    <3>4. maxBal[self] \in Int
      BY SMTT("r30"), <1>3 DEF TypeOK, Ballot
    <3>5. QED
      BY SMTT("r30"), <2>3, <3>1, <3>2, <3>3, <3>4, <1>2, <1>7 DEF Inv, accInv
  <2>4. QED
    BY SMTT("r30"), <2>1, <2>2, <2>3
<1>17. knowsSentInv'
  BY SMTT("r30"), <1>1, <1>2 DEF Inv, knowsSentInv, msgsOfType
<1>18. QED
  BY SMTT("r30"), <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17 DEF Inv

LEMMA AgInvPhase2b ==
  ASSUME Inv, NEW self \in Acceptor, NEW b \in Ballot, AgPhase2b(self, b)
  PROVE  Inv'
<1>1. PICK v \in {vv \in Value :
                    \E Q \in ByzQuorum :
                       \A aa \in Q :
                          \E m \in sentMsgs("2av", b) : /\ m.val = vv
                                                        /\ m.acc = aa} :
         /\ bmsgs' = bmsgs \cup {[type |-> "2b", acc |-> self, bal |-> b, val |-> v]}
         /\ maxVVal' = [maxVVal EXCEPT ![self] = v]
  BY SMTT("r30") DEF AgPhase2b
<1> DEFINE m2b == [type |-> "2b", acc |-> self, bal |-> b, val |-> v]
<1>2. /\ maxBal[self] =< b
      /\ maxBal' = [maxBal EXCEPT ![self] = b]
      /\ maxVBal' = [maxVBal EXCEPT ![self] = b]
      /\ 2avSent' = 2avSent
      /\ knowsSent' = knowsSent
  BY SMTT("r30") DEF AgPhase2b
<1>3. TypeOK
  BY SMTT("r30") DEF Inv
<1>4. msgs \subseteq msgs'
  BY SMTT("r30"), <1>1, <1>2, AgMsgsMono
<1>5. \A a \in Acceptor : maxBal[a] =< maxBal'[a] /\ maxBal'[a] \in Ballot \cup {-1}
  BY SMTT("r30"), <1>2, <1>3 DEF TypeOK, Ballot
<1>6. TypeOK'
  <2>1. m2b \in 2bMessage
    BY SMTT("r30"), <1>1 DEF 2bMessage, ByzAcceptor
  <2>2. QED
    BY SMTT("r30"), <1>1, <1>2, <1>3, <1>5, <2>1 DEF TypeOK, BMessage
<1>7. bmsgsFinite'
  BY SMTT("r30"), <1>1, AgFiniteAdd1 DEF Inv
<1>8. 1bInv1' /\ 1bInv2'
  BY SMTT("r30"), <1>1, <1>4 DEF Inv, 1bInv1, 1bInv2
<1>9. maxBalInv'
  <2> SUFFICES ASSUME NEW m \in bmsgs', m.type \in {"1b", "2av", "2b"}, m.acc \in Acceptor
               PROVE  m.bal =< maxBal'[m.acc]
    BY SMTT("r30") DEF maxBalInv
  <2>1. CASE m = m2b
    <3>1. maxBal'[self] = b
      BY SMTT("r30"), <1>2, <1>3 DEF TypeOK
    <3>2. QED
      BY SMTT("r30"), <2>1, <3>1
  <2>2. CASE m \in bmsgs
    <3>1. m.bal =< maxBal[m.acc] /\ m.bal \in Nat
      BY SMTT("r30"), <2>2, <1>3, AgMsgTypes DEF Inv, maxBalInv
    <3>2. maxBal[m.acc] =< maxBal'[m.acc] /\ maxBal'[m.acc] \in Int /\ maxBal[m.acc] \in Int
      BY SMTT("r30"), <1>3, <1>5 DEF TypeOK
    <3>3. QED
      BY SMTT("r30"), <3>1, <3>2
  <2>3. QED
    BY SMTT("r30"), <1>1, <2>1, <2>2
<1>10. 2avInv1' /\ 2avInv2' /\ 2avInv3'
  BY SMTT("r30"), <1>1, <1>2, <1>4 DEF Inv, 2avInv1, 2avInv2, 2avInv3
<1>11. accInv'
  BY SMTT("r30"), <1>2, <1>3, <1>4, <1>5 DEF Inv, accInv, TypeOK, Ballot
<1>12. knowsSentInv'
  BY SMTT("r30"), <1>1, <1>2 DEF Inv, knowsSentInv, msgsOfType
<1>13. QED
  BY SMTT("r30"), <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12 DEF Inv

LEMMA AgInvLearnsSent ==
  ASSUME Inv, NEW self \in Acceptor, NEW b \in Ballot, AgLearnsSent(self, b)
  PROVE  Inv'
<1>1. PICK S \in SUBSET sentMsgs("1b", b) :
         knowsSent' = [knowsSent EXCEPT ![self] = knowsSent[self] \cup S]
  BY SMTT("r30") DEF AgLearnsSent
<1>2. /\ maxBal' = maxBal
      /\ maxVBal' = maxVBal
      /\ maxVVal' = maxVVal
      /\ 2avSent' = 2avSent
      /\ bmsgs' = bmsgs
  BY SMTT("r30") DEF AgLearnsSent
<1>3. TypeOK
  BY SMTT("r30") DEF Inv
<1>4. \A a \in Acceptor : knowsSent[a] \subseteq knowsSent'[a]
  BY SMTT("r30"), <1>1, <1>3 DEF TypeOK
<1>5. msgs \subseteq msgs'
  BY SMTT("r30"), <1>2, <1>4, AgMsgsMono
<1>6. S \subseteq msgsOfType("1b")
  BY SMTT("r30") DEF sentMsgs, msgsOfType
<1>7. S \subseteq 1bMessage
  BY SMTT("r30"), <1>3, <1>6, AgMsgTypes DEF msgsOfType
<1>8. TypeOK'
  BY SMTT("r30"), <1>1, <1>2, <1>3, <1>7 DEF TypeOK
<1>9. bmsgsFinite'
  BY SMTT("r30"), <1>2 DEF Inv, bmsgsFinite, 1bOr2bMsgs
<1>10. 1bInv1' /\ 2avInv3'
  BY SMTT("r30"), <1>2, <1>5 DEF Inv, 1bInv1, 2avInv3
<1>11. 1bInv2' /\ maxBalInv' /\ 2avInv1' /\ 2avInv2'
  BY SMTT("r30"), <1>2 DEF Inv, 1bInv2, maxBalInv, 2avInv1, 2avInv2
<1>12. accInv'
  BY SMTT("r30"), <1>2, <1>5 DEF Inv, accInv
<1>13. knowsSentInv'
  BY SMTT("r30"), <1>1, <1>2, <1>3, <1>6 DEF Inv, knowsSentInv, TypeOK, msgsOfType
<1>14. QED
  BY SMTT("r30"), <1>8, <1>9, <1>10, <1>11, <1>12, <1>13 DEF Inv

LEMMA AgInvPhase1a ==
  ASSUME Inv, NEW self \in Ballot, AgPhase1a(self)
  PROVE  Inv'
<1> DEFINE m1a == [type |-> "1a", bal |-> self]
<1>1. /\ bmsgs' = bmsgs \cup {m1a}
      /\ maxBal' = maxBal
      /\ maxVBal' = maxVBal
      /\ maxVVal' = maxVVal
      /\ 2avSent' = 2avSent
      /\ knowsSent' = knowsSent
  BY SMTT("r30") DEF AgPhase1a
<1>2. TypeOK
  BY SMTT("r30") DEF Inv
<1>3. msgs \subseteq msgs'
  BY SMTT("r30"), <1>1, AgMsgsMono
<1>4. TypeOK'
  <2>1. m1a \in 1aMessage
    BY SMTT("r30") DEF 1aMessage
  <2>2. QED
    BY SMTT("r30"), <1>1, <1>2, <2>1 DEF TypeOK, BMessage
<1>5. bmsgsFinite'
  BY SMTT("r30"), <1>1, AgFiniteAdd1 DEF Inv
<1>6. 1bInv1' /\ 2avInv3' /\ accInv'
  BY SMTT("r30"), <1>1, <1>3 DEF Inv, 1bInv1, 2avInv3, accInv
<1>7. 1bInv2' /\ maxBalInv' /\ 2avInv1' /\ 2avInv2'
  BY SMTT("r30"), <1>1 DEF Inv, 1bInv2, maxBalInv, 2avInv1, 2avInv2
<1>8. knowsSentInv'
  BY SMTT("r30"), <1>1 DEF Inv, knowsSentInv, msgsOfType
<1>9. QED
  BY SMTT("r30"), <1>4, <1>5, <1>6, <1>7, <1>8 DEF Inv

LEMMA AgInvPhase1c ==
  ASSUME Inv, NEW self \in Ballot, AgPhase1c(self)
  PROVE  Inv'
<1>1. PICK S \in SUBSET [type : {"1c"}, bal : {self}, val : Value] :
         bmsgs' = bmsgs \cup S
  BY SMTT("r30") DEF AgPhase1c
<1>2. /\ maxBal' = maxBal
      /\ maxVBal' = maxVBal
      /\ maxVVal' = maxVVal
      /\ 2avSent' = 2avSent
      /\ knowsSent' = knowsSent
  BY SMTT("r30") DEF AgPhase1c
<1>3. TypeOK
  BY SMTT("r30") DEF Inv
<1>4. msgs \subseteq msgs'
  BY SMTT("r30"), <1>1, <1>2, AgMsgsMono
<1>5. \A m \in S : m.type = "1c"
  BY SMTT("r30")
<1>6. TypeOK'
  <2>1. S \subseteq 1cMessage
    BY SMTT("r30") DEF 1cMessage
  <2>2. QED
    BY SMTT("r30"), <1>1, <1>2, <1>3, <2>1 DEF TypeOK, BMessage
<1>7. bmsgsFinite'
  <2>1. {m \in S : m.type \in {"1b", "2b"}} = {}
    BY SMTT("r30"), <1>5
  <2>2. QED
    BY SMTT("r30"), <1>1, <2>1, FS_EmptySet, AgFiniteAdd DEF Inv
<1>8. 1bInv1' /\ 2avInv3' /\ accInv'
  BY SMTT("r30"), <1>1, <1>2, <1>4, <1>5 DEF Inv, 1bInv1, 2avInv3, accInv
<1>9. 1bInv2' /\ maxBalInv' /\ 2avInv1' /\ 2avInv2'
  BY SMTT("r30"), <1>1, <1>2, <1>5 DEF Inv, 1bInv2, maxBalInv, 2avInv1, 2avInv2
<1>10. knowsSentInv'
  BY SMTT("r30"), <1>1, <1>2 DEF Inv, knowsSentInv, msgsOfType
<1>11. QED
  BY SMTT("r30"), <1>6, <1>7, <1>8, <1>9, <1>10 DEF Inv

LEMMA AgInvFake ==
  ASSUME Inv, NEW self \in FakeAcceptor, AgFake(self)
  PROVE  Inv'
<1>1. PICK m0 \in { mm \in 1bMessage \cup 2avMessage \cup 2bMessage : mm.acc = self} :
         bmsgs' = bmsgs \cup {m0}
  BY SMTT("r30") DEF AgFake
<1>2. /\ maxBal' = maxBal
      /\ maxVBal' = maxVBal
      /\ maxVVal' = maxVVal
      /\ 2avSent' = 2avSent
      /\ knowsSent' = knowsSent
  BY SMTT("r30") DEF AgFake
<1>3. TypeOK
  BY SMTT("r30") DEF Inv
<1>4. m0.acc \notin Acceptor
  BY SMTT("r30"), BQA
<1>5. msgs \subseteq msgs'
  BY SMTT("r30"), <1>1, <1>2, AgMsgsMono
<1>6. TypeOK'
  BY SMTT("r30"), <1>1, <1>2, <1>3 DEF TypeOK, BMessage
<1>7. bmsgsFinite'
  BY SMTT("r30"), <1>1, AgFiniteAdd1 DEF Inv
<1>8. 1bInv1' /\ 2avInv3' /\ accInv'
  BY SMTT("r30"), <1>1, <1>2, <1>4, <1>5 DEF Inv, 1bInv1, 2avInv3, accInv
<1>9. 1bInv2' /\ maxBalInv' /\ 2avInv1' /\ 2avInv2'
  BY SMTT("r30"), <1>1, <1>2, <1>4 DEF Inv, 1bInv2, maxBalInv, 2avInv1, 2avInv2
<1>10. knowsSentInv'
  BY SMTT("r30"), <1>1, <1>2 DEF Inv, knowsSentInv, msgsOfType
<1>11. QED
  BY SMTT("r30"), <1>6, <1>7, <1>8, <1>9, <1>10 DEF Inv

LEMMA AgInvStutter ==
  ASSUME Inv, UNCHANGED vars
  PROVE  Inv'
<1>1. /\ maxBal' = maxBal
      /\ maxVBal' = maxVBal
      /\ maxVVal' = maxVVal
      /\ 2avSent' = 2avSent
      /\ knowsSent' = knowsSent
      /\ bmsgs' = bmsgs
  BY SMTT("r30") DEF vars
<1>2. msgs \subseteq msgs'
  BY SMTT("r30"), <1>1, AgMsgsMono
<1>3. TypeOK' /\ bmsgsFinite'
  BY SMTT("r30"), <1>1 DEF Inv, TypeOK, bmsgsFinite, 1bOr2bMsgs
<1>4. 1bInv1' /\ 2avInv3' /\ accInv'
  BY SMTT("r30"), <1>1, <1>2 DEF Inv, 1bInv1, 2avInv3, accInv
<1>5. 1bInv2' /\ maxBalInv' /\ 2avInv1' /\ 2avInv2'
  BY SMTT("r30"), <1>1 DEF Inv, 1bInv2, maxBalInv, 2avInv1, 2avInv2
<1>6. knowsSentInv'
  BY SMTT("r30"), <1>1 DEF Inv, knowsSentInv, msgsOfType
<1>7. QED
  BY SMTT("r30"), <1>3, <1>4, <1>5, <1>6 DEF Inv

(***************************************************************************)
(* Refinement of P.                                                        *)
(***************************************************************************)
LEMMA AgQuorumIntersect ==
  ASSUME NEW Q1 \in Quorum, NEW Q2 \in Quorum
  PROVE  \E a \in Q1 \cap Q2 : a \in Acceptor
<1>1. PICK B1 \in ByzQuorum : Q1 = B1 \cap Acceptor
  BY SMTT("r30") DEF Quorum
<1>2. PICK B2 \in ByzQuorum : Q2 = B2 \cap Acceptor
  BY SMTT("r30") DEF Quorum
<1>3. B1 \cap B2 \cap Acceptor # {}
  BY SMTT("r30"), BQA
<1>4. QED
  BY SMTT("r30"), <1>1, <1>2, <1>3

LEMMA AgPNext1b ==
  ASSUME NEW self \in Acceptor, NEW b \in Ballot,
         b > PmaxBal[self], P!sentMsgs("1a", b) # {},
         PmaxBal' = [PmaxBal EXCEPT ![self] = b],
         msgs' = msgs \cup {[type |-> "1b", acc |-> self, bal |-> b,
                             mbal |-> maxVBal[self], mval |-> maxVVal[self]]},
         maxVBal' = maxVBal, maxVVal' = maxVVal
  PROVE  P!Next
BY SMTT("r30") DEF P!Next, P!acceptor, P!Ballot, Ballot

LEMMA AgPNext2b ==
  ASSUME NEW self \in Acceptor, NEW b \in Ballot, NEW m \in P!sentMsgs("2a", b),
         b \geq PmaxBal[self],
         PmaxBal' = [PmaxBal EXCEPT ![self] = b],
         maxVBal' = [maxVBal EXCEPT ![self] = b],
         maxVVal' = [maxVVal EXCEPT ![self] = m.val],
         msgs' = msgs \cup {[type |-> "2b", acc |-> self, bal |-> b, val |-> m.val]}
  PROVE  P!Next
BY SMTT("r30") DEF P!Next, P!acceptor, P!Ballot, Ballot

LEMMA AgPNext1a ==
  ASSUME NEW self \in Ballot,
         msgs' = msgs \cup {[type |-> "1a", bal |-> self]},
         PmaxBal' = PmaxBal, maxVBal' = maxVBal, maxVVal' = maxVVal
  PROVE  P!Next
BY SMTT("r30") DEF P!Next, P!leader, P!Ballot, Ballot

LEMMA AgPNext1c ==
  ASSUME NEW self \in Ballot, NEW S \in SUBSET Value,
         \A v \in S : \E Q \in Quorum : P!ShowsSafeAt(Q, self, v),
         msgs' = msgs \cup {[type |-> "1c", bal |-> self, val |-> v] : v \in S},
         PmaxBal' = PmaxBal, maxVBal' = maxVBal, maxVVal' = maxVVal
  PROVE  P!Next
BY SMTT("r30") DEF P!Next, P!leader, P!Ballot, Ballot

LEMMA AgPNext2a ==
  ASSUME NEW self \in Ballot, NEW v \in Value,
         P!sentMsgs("2a", self) = {},
         [type |-> "1c", bal |-> self, val |-> v] \in msgs,
         msgs' = msgs \cup {[type |-> "2a", bal |-> self, val |-> v]},
         PmaxBal' = PmaxBal, maxVBal' = maxVBal, maxVVal' = maxVVal
  PROVE  P!Next
BY SMTT("r30") DEF P!Next, P!leader, P!Ballot, Ballot

LEMMA AgPUnchanged ==
  ASSUME msgs' = msgs, PmaxBal' = PmaxBal, maxVBal' = maxVBal, maxVVal' = maxVVal
  PROVE  UNCHANGED P!vars
BY SMTT("r30") DEF P!vars

LEMMA AgRefInit ==
  Init => P!Init
<1> SUFFICES ASSUME Init PROVE P!Init
  BY SMTT("r30")
<1>1. PmaxBal = [a \in Acceptor |-> -1]
  <2>1. \A a \in Acceptor : AgBals(bmsgs, a) = {}
    BY SMTT("r30") DEF Init, AgBals
  <2>2. MaxBallot({}) = -1
    BY SMTT("r30") DEF MaxBallot
  <2>3. QED
    BY SMTT("r30"), <2>1, <2>2, AgPmaxBalDef
<1>2. msgs = {}
  <2>1. \A Q \in Quorum : Q # {}
    <3> SUFFICES ASSUME NEW Q \in Quorum PROVE Q # {}
      BY SMTT("r30")
    <3>1. \E a \in Q \cap Q : a \in Acceptor
      BY SMTT("r30"), AgQuorumIntersect
    <3>2. QED
      BY SMTT("r30"), <3>1
  <2>2. /\ msgsOfType("1a") = {}
        /\ msgsOfType("1c") = {}
        /\ acceptorMsgsOfType("1b") = {}
        /\ acceptorMsgsOfType("2av") = {}
        /\ acceptorMsgsOfType("2b") = {}
    BY SMTT("r30") DEF Init, msgsOfType, acceptorMsgsOfType
  <2>3. 1bmsgs = {}
    BY SMTT("r30"), <2>2 DEF 1bmsgs
  <2>4. 1cmsgs = {}
    BY SMTT("r30"), <2>2 DEF 1cmsgs
  <2>5. 2amsgs = {}
    BY SMTT("r30"), <2>1, <2>2 DEF 2amsgs
  <2>6. QED
    BY SMTT("r30"), <2>2, <2>3, <2>4, <2>5 DEF msgs
<1>3. P!None = None
  BY SMTT("r30") DEF P!None, None
<1>4. QED
  BY SMTT("r30"), <1>1, <1>2, <1>3 DEF Init, P!Init

LEMMA AgRefPhase1b ==
  ASSUME Inv, NEW self \in Acceptor, NEW b \in Ballot, AgPhase1b(self, b)
  PROVE  P!Next
<1> DEFINE m1b == [type |-> "1b", bal |-> b, acc |-> self, m2av |-> 2avSent[self],
                   mbal |-> maxVBal[self], mval |-> maxVVal[self]]
<1>1. /\ b > maxBal[self]
      /\ sentMsgs("1a", b) # {}
      /\ maxBal' = [maxBal EXCEPT ![self] = b]
      /\ bmsgs' = bmsgs \cup {m1b}
      /\ maxVBal' = maxVBal
      /\ maxVVal' = maxVVal
      /\ 2avSent' = 2avSent
      /\ knowsSent' = knowsSent
  BY SMTT("r30") DEF AgPhase1b
<1>2. TypeOK /\ maxBalInv
  BY SMTT("r30") DEF Inv
<1>3. b > PmaxBal[self]
  <2>1. PmaxBal[self] =< maxBal[self] /\ PmaxBal[self] \in Nat \cup {-1}
    BY SMTT("r30"), <1>2, AgPmaxBalBound
  <2>2. maxBal[self] \in Int
    BY SMTT("r30"), <1>2 DEF TypeOK
  <2>3. QED
    BY SMTT("r30"), <1>1, <2>1, <2>2
<1>4. P!sentMsgs("1a", b) # {}
  <2>1. PICK m \in bmsgs : m.type = "1a" /\ m.bal = b
    BY SMTT("r30"), <1>1 DEF sentMsgs
  <2>2. m \in msgs
    BY SMTT("r30"), <2>1 DEF msgs, msgsOfType
  <2>3. QED
    BY SMTT("r30"), <2>1, <2>2 DEF P!sentMsgs
<1>5. PmaxBal' = [PmaxBal EXCEPT ![self] = b]
  <2>1. maxBal[self] =< b
    BY SMTT("r30"), <1>1, <1>2 DEF TypeOK
  <2>2. QED
    BY SMTT("r30"), <1>1, <1>2, <2>1, AgPmaxBalUpdate
<1>6. msgs' = msgs \cup {[type |-> "1b", acc |-> self, bal |-> b,
                          mbal |-> maxVBal[self], mval |-> maxVVal[self]]}
  <2>1. \A m \in {m1b} : /\ m.type # "1a"
                         /\ m.type # "1c"
                         /\ m.type # "2av"
                         /\ m.type # "2b"
    BY SMTT("r30")
  <2>2. msgsOfType("1a")' = msgsOfType("1a")
    BY SMTT("r30"), <1>1, <2>1, AgAddType
  <2>3. msgsOfType("1c")' = msgsOfType("1c")
    BY SMTT("r30"), <1>1, <2>1, AgAddType
  <2>4. acceptorMsgsOfType("2av")' = acceptorMsgsOfType("2av")
    BY SMTT("r30"), <1>1, <2>1, AgAddType
  <2>5. acceptorMsgsOfType("2b")' = acceptorMsgsOfType("2b")
    BY SMTT("r30"), <1>1, <2>1, AgAddType
  <2>6. acceptorMsgsOfType("1b")' = acceptorMsgsOfType("1b") \cup {m1b}
    BY SMTT("r30"), <1>1, AgAddTypeIn
  <2>7. 1bmsgs' = 1bmsgs \cup {1bRestrict(m1b)}
    BY SMTT("r30"), <2>6, Ag1bmsgsAdd
  <2>8. 1cmsgs' = 1cmsgs
    BY SMTT("r30"), <1>1, <2>3, Ag1cmsgsSame
  <2>9. 2amsgs' = 2amsgs
    BY SMTT("r30"), <2>4, Ag2amsgsSame
  <2>10. 1bRestrict(m1b) = [type |-> "1b", acc |-> self, bal |-> b,
                            mbal |-> maxVBal[self], mval |-> maxVVal[self]]
    BY SMTT("r30") DEF 1bRestrict
  <2>11. QED
    BY SMTT("r30"), <2>2, <2>5, <2>7, <2>8, <2>9, <2>10 DEF msgs
<1>7. QED
  BY SMTT("r30"), <1>1, <1>3, <1>4, <1>5, <1>6, AgPNext1b

LEMMA AgRefPhase2av ==
  ASSUME Inv, Inv', NEW self \in Acceptor, NEW b \in Ballot, AgPhase2av(self, b)
  PROVE  P!Next \/ UNCHANGED P!vars
<1>1. PICK mc \in {ms \in sentMsgs("1c", b) : KnowsSafeAt(self, b, ms.val)} :
         /\ bmsgs' = bmsgs \cup {[type |-> "2av", bal |-> b, val |-> mc.val, acc |-> self]}
         /\ 2avSent' = [2avSent EXCEPT ![self] = {r \in 2avSent[self] : r.val # mc.val}
                                                   \cup {[val |-> mc.val, bal |-> b]}]
  BY SMTT("r30") DEF AgPhase2av
<1> DEFINE v == mc.val
<1> DEFINE m2av == [type |-> "2av", bal |-> b, val |-> v, acc |-> self]
<1> DEFINE m2a == [type |-> "2a", bal |-> b, val |-> v]
<1>2. /\ maxVBal' = maxVBal
      /\ maxVVal' = maxVVal
      /\ knowsSent' = knowsSent
  BY SMTT("r30") DEF AgPhase2av
<1>3. TypeOK
  BY SMTT("r30") DEF Inv
<1>4. mc \in bmsgs /\ mc.type = "1c" /\ mc.bal = b /\ KnowsSafeAt(self, b, v)
  BY SMTT("r30"), <1>1 DEF sentMsgs
<1>5. mc = [type |-> "1c", bal |-> b, val |-> v] /\ v \in Value
  BY SMTT("r30"), <1>3, <1>4, AgMsgTypes
<1>6. [type |-> "1c", bal |-> b, val |-> v] \in msgs
  <2>1. mc \in 1cmsgs
    BY SMTT("r30"), <1>4 DEF 1cmsgs, msgsOfType
  <2>2. QED
    BY SMTT("r30"), <2>1, <1>5 DEF msgs
<1>7. PmaxBal' = PmaxBal
  BY SMTT("r30"), <1>1, AgPmaxBalUnchanged
<1>8. /\ msgsOfType("1a")' = msgsOfType("1a")
      /\ 1bmsgs' = 1bmsgs
      /\ 1cmsgs' = 1cmsgs
      /\ acceptorMsgsOfType("2b")' = acceptorMsgsOfType("2b")
  <2>1. \A m \in {m2av} : /\ m.type # "1a"
                          /\ m.type # "1b"
                          /\ m.type # "1c"
                          /\ m.type # "2b"
    BY SMTT("r30")
  <2>2. msgsOfType("1a")' = msgsOfType("1a")
    BY SMTT("r30"), <1>1, <2>1, AgAddType
  <2>3. acceptorMsgsOfType("1b")' = acceptorMsgsOfType("1b")
    BY SMTT("r30"), <1>1, <2>1, AgAddType
  <2>4. msgsOfType("1c")' = msgsOfType("1c")
    BY SMTT("r30"), <1>1, <2>1, AgAddType
  <2>5. acceptorMsgsOfType("2b")' = acceptorMsgsOfType("2b")
    BY SMTT("r30"), <1>1, <2>1, AgAddType
  <2>6. 1bmsgs' = 1bmsgs
    BY SMTT("r30"), <2>3, Ag1bmsgsSame
  <2>7. 1cmsgs' = 1cmsgs
    BY SMTT("r30"), <1>2, <2>4, Ag1cmsgsSame
  <2>8. QED
    BY SMTT("r30"), <2>2, <2>5, <2>6, <2>7
<1>9. acceptorMsgsOfType("2av")' = acceptorMsgsOfType("2av") \cup {m2av}
  BY SMTT("r30"), <1>1, AgAddTypeIn
<1>10. 2amsgs \subseteq 2amsgs'
  BY SMTT("r30"), <1>9, Ag2amsgsMono
<1>11. 2amsgs' \subseteq 2amsgs \cup {m2a}
  <2> SUFFICES ASSUME NEW m \in 2amsgs', m # m2a
               PROVE  m \in 2amsgs
    BY SMTT("r30")
  <2>1. m \in [type : {"2a"}, bal : Ballot, val : Value]
    BY SMTT("r30") DEF 2amsgs
  <2>2. m.bal # b \/ m.val # v
    BY SMTT("r30"), <2>1
  <2>3. PICK Q \in Quorum :
          \A a \in Q :
            \E mm \in acceptorMsgsOfType("2av")' :
               /\ mm.acc = a
               /\ mm.bal = m.bal
               /\ mm.val = m.val
    BY SMTT("r30") DEF 2amsgs
  <2>4. \A a \in Q :
            \E mm \in acceptorMsgsOfType("2av") :
               /\ mm.acc = a
               /\ mm.bal = m.bal
               /\ mm.val = m.val
    BY SMTT("r30"), <2>2, <2>3, <1>9
  <2>5. QED
    BY SMTT("r30"), <2>1, <2>4 DEF 2amsgs
<1>12. msgs' = msgs \cup 2amsgs'
  BY SMTT("r30"), <1>8, <1>10 DEF msgs
<1>13. CASE m2a \in 2amsgs \/ m2a \notin 2amsgs'
  <2>1. 2amsgs' = 2amsgs
    BY ZenonT(60), <1>10, <1>11, <1>13
  <2>2. msgs' = msgs
    BY SMTT("r30"), <1>12, <2>1 DEF msgs
  <2>3. QED
    BY SMTT("r30"), <1>2, <1>7, <2>2, AgPUnchanged
<1>14. CASE m2a \notin 2amsgs /\ m2a \in 2amsgs'
  <2>1. msgs' = msgs \cup {m2a}
    BY SMTT("r30"), <1>10, <1>11, <1>12, <1>14 DEF msgs
  <2>2. P!sentMsgs("2a", b) = {}
    <3> SUFFICES ASSUME NEW m \in msgs, m.type = "2a", m.bal = b
                 PROVE  FALSE
      BY SMTT("r30") DEF P!sentMsgs
    <3>1. m \in 2amsgs
      BY SMTT("r30"), AgMsgs2a
    <3>2. m \in [type : {"2a"}, bal : Ballot, val : Value]
      BY SMTT("r30"), <3>1 DEF 2amsgs
    <3>3. m.val # v
      BY SMTT("r30"), <1>14, <3>1, <3>2
    <3>4. PICK Q1 \in Quorum :
            \A a \in Q1 :
              \E mm \in acceptorMsgsOfType("2av") :
                 /\ mm.acc = a
                 /\ mm.bal = b
                 /\ mm.val = m.val
      BY SMTT("r30"), <3>1 DEF 2amsgs
    <3>5. PICK Q2 \in Quorum :
            \A a \in Q2 :
              \E mm \in acceptorMsgsOfType("2av")' :
                 /\ mm.acc = a
                 /\ mm.bal = b
                 /\ mm.val = v
      BY SMTT("r30"), <1>14 DEF 2amsgs
    <3>6. PICK a \in Q1 \cap Q2 : a \in Acceptor
      BY SMTT("r30"), AgQuorumIntersect
    <3>7. PICK mm1 \in acceptorMsgsOfType("2av") :
                 /\ mm1.acc = a
                 /\ mm1.bal = b
                 /\ mm1.val = m.val
      BY SMTT("r30"), <3>4, <3>6
    <3>8. PICK mm2 \in acceptorMsgsOfType("2av")' :
                 /\ mm2.acc = a
                 /\ mm2.bal = b
                 /\ mm2.val = v
      BY SMTT("r30"), <3>5, <3>6
    <3>9. mm1 \in bmsgs' /\ mm1.type = "2av" /\ mm2 \in bmsgs' /\ mm2.type = "2av"
      BY SMTT("r30"), <1>1, <3>7, <3>8 DEF acceptorMsgsOfType, msgsOfType
    <3>10. mm1 = mm2
      BY SMTT("r30"), <3>6, <3>7, <3>8, <3>9 DEF Inv, 2avInv1
    <3>11. QED
      BY SMTT("r30"), <3>3, <3>7, <3>8, <3>10
  <2>3. QED
    BY SMTT("r30"), <1>2, <1>5, <1>6, <1>7, <2>1, <2>2, AgPNext2a
<1>15. QED
  BY SMTT("r30"), <1>13, <1>14

LEMMA AgRefPhase2b ==
  ASSUME Inv, NEW self \in Acceptor, NEW b \in Ballot, AgPhase2b(self, b)
  PROVE  P!Next
<1>1. PICK v \in {vv \in Value :
                    \E Q \in ByzQuorum :
                       \A aa \in Q :
                          \E m \in sentMsgs("2av", b) : /\ m.val = vv
                                                        /\ m.acc = aa} :
         /\ bmsgs' = bmsgs \cup {[type |-> "2b", acc |-> self, bal |-> b, val |-> v]}
         /\ maxVVal' = [maxVVal EXCEPT ![self] = v]
  BY SMTT("r30") DEF AgPhase2b
<1> DEFINE m2b == [type |-> "2b", acc |-> self, bal |-> b, val |-> v]
<1> DEFINE m2a == [type |-> "2a", bal |-> b, val |-> v]
<1>2. /\ maxBal[self] =< b
      /\ maxBal' = [maxBal EXCEPT ![self] = b]
      /\ maxVBal' = [maxVBal EXCEPT ![self] = b]
      /\ 2avSent' = 2avSent
      /\ knowsSent' = knowsSent
  BY SMTT("r30") DEF AgPhase2b
<1>3. TypeOK /\ maxBalInv
  BY SMTT("r30") DEF Inv
<1>4. b \geq PmaxBal[self]
  <2>1. PmaxBal[self] =< maxBal[self] /\ PmaxBal[self] \in Nat \cup {-1}
    BY SMTT("r30"), <1>3, AgPmaxBalBound
  <2>2. maxBal[self] \in Int
    BY SMTT("r30"), <1>3 DEF TypeOK
  <2>3. QED
    BY SMTT("r30"), <1>2, <2>1, <2>2
<1>5. m2a \in 2amsgs
  <2>1. PICK BQ \in ByzQuorum :
          \A aa \in BQ : \E m \in sentMsgs("2av", b) : /\ m.val = v
                                                      /\ m.acc = aa
    BY SMTT("r30"), <1>1
  <2>2. BQ \cap Acceptor \in Quorum
    BY SMTT("r30"), AgQuorum
  <2>3. \A a \in BQ \cap Acceptor :
          \E mm \in acceptorMsgsOfType("2av") : /\ mm.acc = a
                                                /\ mm.bal = m2a.bal
                                                /\ mm.val = m2a.val
    BY SMTT("r30"), <2>1 DEF sentMsgs, acceptorMsgsOfType, msgsOfType
  <2>4. m2a \in [type : {"2a"}, bal : Ballot, val : Value]
    BY SMTT("r30"), <1>1
  <2>5. QED
    BY SMTT("r30"), <2>2, <2>3, <2>4 DEF 2amsgs
<1>6. m2a \in P!sentMsgs("2a", b)
  BY SMTT("r30"), <1>5 DEF P!sentMsgs, msgs
<1>7. PmaxBal' = [PmaxBal EXCEPT ![self] = b]
  BY SMTT("r30"), <1>1, <1>2, <1>3, AgPmaxBalUpdate
<1>8. msgs' = msgs \cup {[type |-> "2b", acc |-> self, bal |-> b, val |-> m2a.val]}
  <2>1. \A m \in {m2b} : /\ m.type # "1a"
                         /\ m.type # "1b"
                         /\ m.type # "1c"
                         /\ m.type # "2av"
    BY SMTT("r30")
  <2>2. msgsOfType("1a")' = msgsOfType("1a")
    BY SMTT("r30"), <1>1, <2>1, AgAddType
  <2>3. acceptorMsgsOfType("1b")' = acceptorMsgsOfType("1b")
    BY SMTT("r30"), <1>1, <2>1, AgAddType
  <2>4. msgsOfType("1c")' = msgsOfType("1c")
    BY SMTT("r30"), <1>1, <2>1, AgAddType
  <2>5. acceptorMsgsOfType("2av")' = acceptorMsgsOfType("2av")
    BY SMTT("r30"), <1>1, <2>1, AgAddType
  <2>6. acceptorMsgsOfType("2b")' = acceptorMsgsOfType("2b") \cup {m2b}
    BY SMTT("r30"), <1>1, AgAddTypeIn
  <2>7. 1bmsgs' = 1bmsgs
    BY SMTT("r30"), <2>3, Ag1bmsgsSame
  <2>8. 1cmsgs' = 1cmsgs
    BY SMTT("r30"), <1>2, <2>4, Ag1cmsgsSame
  <2>9. 2amsgs' = 2amsgs
    BY SMTT("r30"), <2>5, Ag2amsgsSame
  <2>10. QED
    BY SMTT("r30"), <2>2, <2>6, <2>7, <2>8, <2>9 DEF msgs
<1>9. maxVVal' = [maxVVal EXCEPT ![self] = m2a.val]
  BY SMTT("r30"), <1>1
<1>10. QED
  BY SMTT("r30"), <1>2, <1>4, <1>6, <1>7, <1>8, <1>9, AgPNext2b

LEMMA AgRefLearnsSent ==
  ASSUME Inv, Inv', NEW self \in Acceptor, NEW b \in Ballot, AgLearnsSent(self, b)
  PROVE  P!Next
<1>1. PICK S \in SUBSET sentMsgs("1b", b) :
         knowsSent' = [knowsSent EXCEPT ![self] = knowsSent[self] \cup S]
  BY SMTT("r30") DEF AgLearnsSent
<1>2. /\ maxBal' = maxBal
      /\ maxVBal' = maxVBal
      /\ maxVVal' = maxVVal
      /\ 2avSent' = 2avSent
      /\ bmsgs' = bmsgs
  BY SMTT("r30") DEF AgLearnsSent
<1>3. TypeOK /\ TypeOK'
  BY SMTT("r30") DEF Inv
<1> DEFINE SV == {v \in Value : [type |-> "1c", bal |-> b, val |-> v] \in 1cmsgs'}
<1>4. \A a \in Acceptor : knowsSent'[a] \subseteq msgsOfType("1b")
  BY SMTT("r30"), <1>2 DEF Inv, knowsSentInv, msgsOfType
<1>5. \A v \in SV : \E Q \in Quorum : P!ShowsSafeAt(Q, b, v)
  <2> SUFFICES ASSUME NEW v \in SV
               PROVE  \E Q \in Quorum : P!ShowsSafeAt(Q, b, v)
    BY SMTT("r30")
  <2>1. PICK a \in Acceptor : KnowsSafeAt(a, b, v)'
    BY SMTT("r30") DEF 1cmsgs, msgsOfType
  <2>2. AgKS({m \in knowsSent'[a] : m.bal = b}, b, v)
    BY ZenonT(60), <2>1, AgKSDefPrime
  <2>3. {m \in knowsSent'[a] : m.bal = b} \in SUBSET msgsOfType("1b")
    BY SMTT("r30"), <1>4
  <2>4. \A mm \in {m \in knowsSent'[a] : m.bal = b} : mm.bal = b
    BY SMTT("r30")
  <2>5. QED
    BY SMTT("r30"), <2>2, <2>3, <2>4, AgShowsSafe DEF Inv
<1>6. \A a \in Acceptor : knowsSent[a] \subseteq knowsSent'[a]
  BY SMTT("r30"), <1>1, <1>3 DEF TypeOK
<1>7. 1cmsgs' = 1cmsgs \cup {[type |-> "1c", bal |-> b, val |-> v] : v \in SV}
  <2>1. 1cmsgs \subseteq 1cmsgs'
    <3>1. msgsOfType("1c") \subseteq msgsOfType("1c")'
      BY SMTT("r30"), <1>2 DEF msgsOfType
    <3>2. QED
      BY SMTT("r30"), <1>6, <3>1, Ag1cMono
  <2>2. {[type |-> "1c", bal |-> b, val |-> v] : v \in SV} \subseteq 1cmsgs'
    BY SMTT("r30")
  <2>3. ASSUME NEW m \in 1cmsgs', m \notin 1cmsgs
        PROVE  m \in {[type |-> "1c", bal |-> b, val |-> v] : v \in SV}
    <3>1. m \in bmsgs /\ m.type = "1c"
      BY SMTT("r30"), <1>2 DEF 1cmsgs, msgsOfType
    <3>2. PICK a \in Acceptor : KnowsSafeAt(a, m.bal, m.val)'
      BY SMTT("r30") DEF 1cmsgs
    <3>3. \A a2 \in Acceptor : ~KnowsSafeAt(a2, m.bal, m.val)
      BY SMTT("r30"), <2>3, <3>1 DEF 1cmsgs, msgsOfType
    <3>4. a = self
      <4>1. SUFFICES ASSUME a # self PROVE FALSE
        BY SMTT("r30")
      <4>2. knowsSent'[a] = knowsSent[a]
        BY SMTT("r30"), <1>1, <1>3, <4>1 DEF TypeOK
      <4>3. KnowsSafeAt(a, m.bal, m.val)
        BY SMTT("r30"), <3>2, <4>2, AgKSDef, AgKSDefPrime
      <4>4. QED
        BY SMTT("r30"), <3>3, <4>3
    <3>5. m.bal = b
      <4>1. SUFFICES ASSUME m.bal # b PROVE FALSE
        BY SMTT("r30")
      <4>2. {mk \in knowsSent'[self] : mk.bal = m.bal} = {mk \in knowsSent[self] : mk.bal = m.bal}
        BY SMTT("r30"), <1>1, <1>3, <4>1 DEF TypeOK, sentMsgs
      <4>3. KnowsSafeAt(self, m.bal, m.val)
        BY ZenonT(60), <3>2, <3>4, <4>2, AgKSDef, AgKSDefPrime
      <4>4. QED
        BY SMTT("r30"), <3>3, <4>3
    <3>6. m = [type |-> "1c", bal |-> m.bal, val |-> m.val] /\ m.val \in Value
      BY SMTT("r30"), <1>3, <3>1, AgMsgTypes
    <3>7. m.val \in SV
      BY SMTT("r30"), <3>5, <3>6
    <3>8. QED
      BY SMTT("r30"), <3>5, <3>6, <3>7
  <2>4. QED
    BY SMTT("r30"), <2>1, <2>2, <2>3
<1>8. msgs' = msgs \cup {[type |-> "1c", bal |-> b, val |-> v] : v \in SV}
  <2>1. /\ msgsOfType("1a")' = msgsOfType("1a")
        /\ acceptorMsgsOfType("1b")' = acceptorMsgsOfType("1b")
        /\ acceptorMsgsOfType("2av")' = acceptorMsgsOfType("2av")
        /\ acceptorMsgsOfType("2b")' = acceptorMsgsOfType("2b")
    BY SMTT("r30"), <1>2 DEF msgsOfType, acceptorMsgsOfType
  <2>2. 1bmsgs' = 1bmsgs
    BY SMTT("r30"), <2>1, Ag1bmsgsSame
  <2>3. 2amsgs' = 2amsgs
    BY SMTT("r30"), <2>1, Ag2amsgsSame
  <2>4. QED
    BY SMTT("r30"), <1>7, <2>1, <2>2, <2>3 DEF msgs
<1>9. PmaxBal' = PmaxBal
  <2>1. bmsgs' = bmsgs \cup {}
    BY SMTT("r30"), <1>2
  <2>2. QED
    BY SMTT("r30"), <2>1, AgPmaxBalUnchanged
<1>10. SV \in SUBSET Value
  BY SMTT("r30")
<1>11. QED
  BY SMTT("r30"), <1>2, <1>5, <1>8, <1>9, <1>10, AgPNext1c

LEMMA AgRefPhase1a ==
  ASSUME Inv, NEW self \in Ballot, AgPhase1a(self)
  PROVE  P!Next
<1> DEFINE m1a == [type |-> "1a", bal |-> self]
<1>1. /\ bmsgs' = bmsgs \cup {m1a}
      /\ maxBal' = maxBal
      /\ maxVBal' = maxVBal
      /\ maxVVal' = maxVVal
      /\ 2avSent' = 2avSent
      /\ knowsSent' = knowsSent
  BY SMTT("r30") DEF AgPhase1a
<1>2. msgs' = msgs \cup {m1a}
  <2>1. \A m \in {m1a} : /\ m.type # "1b"
                         /\ m.type # "1c"
                         /\ m.type # "2av"
                         /\ m.type # "2b"
    BY SMTT("r30")
  <2>2. msgsOfType("1a")' = msgsOfType("1a") \cup {m1a}
    BY SMTT("r30"), <1>1, AgAddTypeIn
  <2>3. acceptorMsgsOfType("1b")' = acceptorMsgsOfType("1b")
    BY SMTT("r30"), <1>1, <2>1, AgAddType
  <2>4. msgsOfType("1c")' = msgsOfType("1c")
    BY SMTT("r30"), <1>1, <2>1, AgAddType
  <2>5. acceptorMsgsOfType("2av")' = acceptorMsgsOfType("2av")
    BY SMTT("r30"), <1>1, <2>1, AgAddType
  <2>6. acceptorMsgsOfType("2b")' = acceptorMsgsOfType("2b")
    BY SMTT("r30"), <1>1, <2>1, AgAddType
  <2>7. 1bmsgs' = 1bmsgs
    BY SMTT("r30"), <2>3, Ag1bmsgsSame
  <2>8. 1cmsgs' = 1cmsgs
    BY SMTT("r30"), <1>1, <2>4, Ag1cmsgsSame
  <2>9. 2amsgs' = 2amsgs
    BY SMTT("r30"), <2>5, Ag2amsgsSame
  <2>10. QED
    BY SMTT("r30"), <2>2, <2>6, <2>7, <2>8, <2>9 DEF msgs
<1>3. PmaxBal' = PmaxBal
  BY SMTT("r30"), <1>1, AgPmaxBalUnchanged
<1>4. QED
  BY SMTT("r30"), <1>1, <1>2, <1>3, AgPNext1a

LEMMA AgRefPhase1c ==
  ASSUME Inv, NEW self \in Ballot, AgPhase1c(self)
  PROVE  P!Next
<1>1. PICK S \in SUBSET [type : {"1c"}, bal : {self}, val : Value] :
         bmsgs' = bmsgs \cup S
  BY SMTT("r30") DEF AgPhase1c
<1>2. /\ maxBal' = maxBal
      /\ maxVBal' = maxVBal
      /\ maxVVal' = maxVVal
      /\ 2avSent' = 2avSent
      /\ knowsSent' = knowsSent
  BY SMTT("r30") DEF AgPhase1c
<1>3. \A m \in S : /\ m.type = "1c"
                   /\ m = [type |-> "1c", bal |-> self, val |-> m.val]
                   /\ m.val \in Value
  BY SMTT("r30")
<1> DEFINE SV == {v \in Value : [type |-> "1c", bal |-> self, val |-> v] \in 1cmsgs'}
<1>4. /\ msgsOfType("1a")' = msgsOfType("1a")
      /\ 1bmsgs' = 1bmsgs
      /\ 2amsgs' = 2amsgs
      /\ acceptorMsgsOfType("2b")' = acceptorMsgsOfType("2b")
      /\ msgsOfType("1c")' = msgsOfType("1c") \cup S
  <2>1. \A m \in S : /\ m.type # "1a"
                     /\ m.type # "1b"
                     /\ m.type # "2av"
                     /\ m.type # "2b"
    BY SMTT("r30"), <1>3
  <2>2. msgsOfType("1a")' = msgsOfType("1a")
    BY SMTT("r30"), <1>1, <2>1, AgAddType
  <2>3. acceptorMsgsOfType("1b")' = acceptorMsgsOfType("1b")
    BY SMTT("r30"), <1>1, <2>1, AgAddType
  <2>4. acceptorMsgsOfType("2av")' = acceptorMsgsOfType("2av")
    BY SMTT("r30"), <1>1, <2>1, AgAddType
  <2>5. acceptorMsgsOfType("2b")' = acceptorMsgsOfType("2b")
    BY SMTT("r30"), <1>1, <2>1, AgAddType
  <2>6. 1bmsgs' = 1bmsgs
    BY SMTT("r30"), <2>3, Ag1bmsgsSame
  <2>7. 2amsgs' = 2amsgs
    BY SMTT("r30"), <2>4, Ag2amsgsSame
  <2>8. msgsOfType("1c")' = msgsOfType("1c") \cup S
    BY SMTT("r30"), <1>1, <1>3 DEF msgsOfType
  <2>9. QED
    BY SMTT("r30"), <2>2, <2>5, <2>6, <2>7, <2>8
<1>5. 1cmsgs' = 1cmsgs \cup {[type |-> "1c", bal |-> self, val |-> v] : v \in SV}
  <2>1. \A a, bb, vv : KnowsSafeAt(a, bb, vv)' <=> KnowsSafeAt(a, bb, vv)
    BY SMTT("r30"), <1>2, AgKSSame
  <2>2. 1cmsgs' = {m \in msgsOfType("1c") \cup S :
                     \E a \in Acceptor : KnowsSafeAt(a, m.bal, m.val)}
    BY SMTT("r30"), <1>4, <2>1 DEF 1cmsgs
  <2>3. 1cmsgs \subseteq 1cmsgs'
    BY SMTT("r30"), <2>2 DEF 1cmsgs
  <2>4. {[type |-> "1c", bal |-> self, val |-> v] : v \in SV} \subseteq 1cmsgs'
    BY SMTT("r30")
  <2>5. ASSUME NEW m \in 1cmsgs', m \notin 1cmsgs
        PROVE  m \in {[type |-> "1c", bal |-> self, val |-> v] : v \in SV}
    <3>1. m \in S
      BY SMTT("r30"), <2>2, <2>5 DEF 1cmsgs
    <3>2. m = [type |-> "1c", bal |-> self, val |-> m.val] /\ m.val \in Value
      BY SMTT("r30"), <1>3, <3>1
    <3>3. m.val \in SV
      BY SMTT("r30"), <3>2, <2>5
    <3>4. QED
      BY SMTT("r30"), <3>2, <3>3
  <2>6. QED
    BY SMTT("r30"), <2>3, <2>4, <2>5
<1>6. msgs' = msgs \cup {[type |-> "1c", bal |-> self, val |-> v] : v \in SV}
  BY SMTT("r30"), <1>4, <1>5 DEF msgs
<1>7. \A v \in SV : \E Q \in Quorum : P!ShowsSafeAt(Q, self, v)
  <2> SUFFICES ASSUME NEW v \in SV
               PROVE  \E Q \in Quorum : P!ShowsSafeAt(Q, self, v)
    BY SMTT("r30")
  <2>1. PICK a \in Acceptor : KnowsSafeAt(a, self, v)'
    BY SMTT("r30") DEF 1cmsgs, msgsOfType
  <2>2. KnowsSafeAt(a, self, v)
    BY SMTT("r30"), <1>2, <2>1, AgKSSame
  <2>3. AgKS({m \in knowsSent[a] : m.bal = self}, self, v)
    BY ZenonT(60), <2>2, AgKSDef
  <2>4. {m \in knowsSent[a] : m.bal = self} \in SUBSET msgsOfType("1b")
    BY SMTT("r30") DEF Inv, knowsSentInv
  <2>5. \A mm \in {m \in knowsSent[a] : m.bal = self} : mm.bal = self
    BY SMTT("r30")
  <2>6. QED
    BY SMTT("r30"), <2>3, <2>4, <2>5, AgShowsSafe DEF Inv
<1>8. PmaxBal' = PmaxBal
  BY SMTT("r30"), <1>1, <1>3, AgPmaxBalUnchanged
<1>9. SV \in SUBSET Value
  BY SMTT("r30")
<1>10. QED
  BY SMTT("r30"), <1>2, <1>6, <1>7, <1>8, <1>9, AgPNext1c

LEMMA AgRefFake ==
  ASSUME Inv, NEW self \in FakeAcceptor, AgFake(self)
  PROVE  UNCHANGED P!vars
<1>1. PICK m0 \in { mm \in 1bMessage \cup 2avMessage \cup 2bMessage : mm.acc = self} :
         bmsgs' = bmsgs \cup {m0}
  BY SMTT("r30") DEF AgFake
<1>2. /\ maxBal' = maxBal
      /\ maxVBal' = maxVBal
      /\ maxVVal' = maxVVal
      /\ 2avSent' = 2avSent
      /\ knowsSent' = knowsSent
  BY SMTT("r30") DEF AgFake
<1>3. m0.acc \notin Acceptor /\ m0.type \in {"1b", "2av", "2b"}
  BY SMTT("r30"), BQA DEF 1bMessage, 2avMessage, 2bMessage
<1>4. /\ msgsOfType("1a")' = msgsOfType("1a")
      /\ 1bmsgs' = 1bmsgs
      /\ 1cmsgs' = 1cmsgs
      /\ 2amsgs' = 2amsgs
      /\ acceptorMsgsOfType("2b")' = acceptorMsgsOfType("2b")
  <2>1. \A m \in {m0} : m.type # "1a" /\ m.type # "1c"
    BY SMTT("r30"), <1>3
  <2>2. \A t : \A m \in {m0} : m.type = t => m.acc \notin Acceptor
    BY SMTT("r30"), <1>3
  <2>3. msgsOfType("1a")' = msgsOfType("1a")
    BY SMTT("r30"), <1>1, <2>1, AgAddType
  <2>4. msgsOfType("1c")' = msgsOfType("1c")
    BY SMTT("r30"), <1>1, <2>1, AgAddType
  <2>5. acceptorMsgsOfType("1b")' = acceptorMsgsOfType("1b")
    BY SMTT("r30"), <1>1, <2>2, AgAddAcc
  <2>6. acceptorMsgsOfType("2av")' = acceptorMsgsOfType("2av")
    BY SMTT("r30"), <1>1, <2>2, AgAddAcc
  <2>7. acceptorMsgsOfType("2b")' = acceptorMsgsOfType("2b")
    BY SMTT("r30"), <1>1, <2>2, AgAddAcc
  <2>8. 1bmsgs' = 1bmsgs
    BY SMTT("r30"), <2>5, Ag1bmsgsSame
  <2>9. 1cmsgs' = 1cmsgs
    BY SMTT("r30"), <1>2, <2>4, Ag1cmsgsSame
  <2>10. 2amsgs' = 2amsgs
    BY SMTT("r30"), <2>6, Ag2amsgsSame
  <2>11. QED
    BY SMTT("r30"), <2>3, <2>7, <2>8, <2>9, <2>10
<1>5. msgs' = msgs
  BY SMTT("r30"), <1>4 DEF msgs
<1>6. PmaxBal' = PmaxBal
  BY SMTT("r30"), <1>1, <1>3, AgPmaxBalUnchanged
<1>7. QED
  BY SMTT("r30"), <1>2, <1>5, <1>6, AgPUnchanged

LEMMA AgRefStutter ==
  ASSUME UNCHANGED vars
  PROVE  UNCHANGED P!vars
<1>1. /\ maxBal' = maxBal
      /\ maxVBal' = maxVBal
      /\ maxVVal' = maxVVal
      /\ 2avSent' = 2avSent
      /\ knowsSent' = knowsSent
      /\ bmsgs' = bmsgs
  BY SMTT("r30") DEF vars
<1>2. msgs' = msgs
  <2>1. /\ msgsOfType("1a")' = msgsOfType("1a")
        /\ msgsOfType("1c")' = msgsOfType("1c")
        /\ acceptorMsgsOfType("1b")' = acceptorMsgsOfType("1b")
        /\ acceptorMsgsOfType("2av")' = acceptorMsgsOfType("2av")
        /\ acceptorMsgsOfType("2b")' = acceptorMsgsOfType("2b")
    BY SMTT("r30"), <1>1 DEF msgsOfType, acceptorMsgsOfType
  <2>2. 1bmsgs' = 1bmsgs
    BY SMTT("r30"), <2>1, Ag1bmsgsSame
  <2>3. 1cmsgs' = 1cmsgs
    BY SMTT("r30"), <1>1, <2>1, Ag1cmsgsSame
  <2>4. 2amsgs' = 2amsgs
    BY SMTT("r30"), <2>1, Ag2amsgsSame
  <2>5. QED
    BY SMTT("r30"), <2>1, <2>2, <2>3, <2>4 DEF msgs
<1>3. PmaxBal' = PmaxBal
  <2>1. bmsgs' = bmsgs \cup {}
    BY SMTT("r30"), <1>1
  <2>2. QED
    BY SMTT("r30"), <2>1, AgPmaxBalUnchanged
<1>4. QED
  BY SMTT("r30"), <1>1, <1>2, <1>3, AgPUnchanged

\* END AGENT HELPERS

THEOREM Invariance == Spec => []Inv
\* BEGIN AGENT PROOF tlaplus_examples_byzpaxos/BPConProof_Invariance.tla
<1>1. Init => Inv
  BY SMTT("r30"), AgInit
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars
               PROVE  Inv'
    BY SMTT("r30")
  <2>1. CASE UNCHANGED vars
    BY SMTT("r30"), <2>1, AgInvStutter
  <2>2. CASE Next
    <3>1. CASE \E self \in Acceptor : \E b \in Ballot :
                 \/ AgPhase1b(self, b)
                 \/ AgPhase2av(self, b)
                 \/ AgPhase2b(self, b)
                 \/ AgLearnsSent(self, b)
      <4>1. PICK self \in Acceptor, b \in Ballot :
                 \/ AgPhase1b(self, b)
                 \/ AgPhase2av(self, b)
                 \/ AgPhase2b(self, b)
                 \/ AgLearnsSent(self, b)
        BY SMTT("r30"), <3>1
      <4>2. QED
        BY SMTT("r30"), <4>1, AgInvPhase1b, AgInvPhase2av, AgInvPhase2b, AgInvLearnsSent
    <3>2. CASE \E self \in Ballot : AgPhase1a(self) \/ AgPhase1c(self)
      BY SMTT("r30"), <3>2, AgInvPhase1a, AgInvPhase1c
    <3>3. CASE \E self \in FakeAcceptor : AgFake(self)
      BY SMTT("r30"), <3>3, AgInvFake
    <3>4. QED
      BY SMTT("r30"), <2>2, <3>1, <3>2, <3>3, AgNextDef
  <2>3. QED
    BY SMTT("r30"), <2>1, <2>2
<1>3. QED
  BY <1>1, <1>2, LS4T(60) DEF Spec
\* END AGENT PROOF tlaplus_examples_byzpaxos/BPConProof_Invariance.tla

THEOREM Spec => P!Spec
\* BEGIN AGENT PROOF tlaplus_examples_byzpaxos/BPConProof_P_Spec.tla
<1>1. Init => P!Init
  BY SMTT("r30"), AgRefInit
<1>2. Inv /\ Inv' /\ [Next]_vars => [P!Next]_P!vars
  <2> SUFFICES ASSUME Inv, Inv', [Next]_vars
               PROVE  [P!Next]_P!vars
    BY SMTT("r30")
  <2>1. CASE UNCHANGED vars
    BY SMTT("r30"), <2>1, AgRefStutter
  <2>2. CASE Next
    <3>1. CASE \E self \in Acceptor : \E b \in Ballot :
                 \/ AgPhase1b(self, b)
                 \/ AgPhase2av(self, b)
                 \/ AgPhase2b(self, b)
                 \/ AgLearnsSent(self, b)
      <4>1. PICK self \in Acceptor, b \in Ballot :
                 \/ AgPhase1b(self, b)
                 \/ AgPhase2av(self, b)
                 \/ AgPhase2b(self, b)
                 \/ AgLearnsSent(self, b)
        BY SMTT("r30"), <3>1
      <4>2. QED
        BY SMTT("r30"), <4>1, AgRefPhase1b, AgRefPhase2av, AgRefPhase2b, AgRefLearnsSent
    <3>2. CASE \E self \in Ballot : AgPhase1a(self) \/ AgPhase1c(self)
      BY SMTT("r30"), <3>2, AgRefPhase1a, AgRefPhase1c
    <3>3. CASE \E self \in FakeAcceptor : AgFake(self)
      BY SMTT("r30"), <3>3, AgRefFake
    <3>4. QED
      BY SMTT("r30"), <2>2, <3>1, <3>2, <3>3, AgNextDef
  <2>3. QED
    BY SMTT("r30"), <2>1, <2>2
<1>3. QED
  BY <1>1, <1>2, Invariance, LS4T(60) DEF Spec, P!Spec
\* END AGENT PROOF tlaplus_examples_byzpaxos/BPConProof_P_Spec.tla

THEOREM chosen \subseteq P!chosen
\* BEGIN AGENT PROOF tlaplus_examples_byzpaxos/BPConProof_line2170.tla
<1> SUFFICES ASSUME NEW v \in chosen
             PROVE  v \in P!chosen
  BY SMTT("r30")
<1>1. PICK BQ \in ByzQuorum, b \in Ballot :
              \A a \in BQ : \E m \in msgs : /\ m.type = "2b"
                                            /\ m.acc  = a
                                            /\ m.bal  = b
                                            /\ m.val  = v
  BY SMTT("r30") DEF chosen
<1>2. BQ \cap Acceptor \in Quorum
  BY SMTT("r30") DEF Quorum
<1>3. v \in Value
  BY SMTT("r30") DEF chosen
<1>4. \A a \in BQ \cap Acceptor : \E m \in msgs : /\ m.type = "2b"
                                                  /\ m.acc  = a
                                                  /\ m.bal  = b
                                                  /\ m.val  = v
  BY SMTT("r30"), <1>1
<1>5. b \in P!Ballot
  BY SMTT("r30") DEF Ballot, P!Ballot
<1> QED
  BY SMTT("r30"), <1>2, <1>3, <1>4, <1>5 DEF P!chosen
\* END AGENT PROOF tlaplus_examples_byzpaxos/BPConProof_line2170.tla
====
