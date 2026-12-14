---- MODULE VoteProof ----
EXTENDS VoteProofDefs

\* BEGIN AGENT HELPERS
(***************************************************************************)
(* Basic facts about quorums and values.                                   *)
(***************************************************************************)
LEMMA QuorumInter ==
  \A Q1, Q2 \in Quorum : \E a \in Acceptor : a \in Q1 /\ a \in Q2
<1> SUFFICES ASSUME NEW Q1 \in Quorum, NEW Q2 \in Quorum
             PROVE  \E a \in Acceptor : a \in Q1 /\ a \in Q2
  OBVIOUS
<1>1. Q1 \cap Q2 # {}
  BY QA
<1>2. PICK a \in Q1 \cap Q2 : TRUE
  BY <1>1
<1>3. a \in Acceptor
  BY <1>2, QA
<1> QED BY <1>2, <1>3

LEMMA SomeValue == \E v \in Value : v \in Value
BY ValueNonempty

(***************************************************************************)
(* Unfolding the recursive definition of SafeAt.                           *)
(***************************************************************************)
SafeAtRHS(b, v) ==
  \/ b = 0
  \/ \E Q \in Quorum :
       /\ \A a \in Q : maxBal[a] \geq b
       /\ \E c \in -1..(b-1) :
            /\ (c # -1) => /\ SafeAt(c, v)
                           /\ \A a \in Q :
                                \A w \in Value :
                                   VotedFor(a, c, w) => (w = v)
            /\ \A d \in (c+1)..(b-1), a \in Q : DidNotVoteIn(a, d)

LEMMA SafeAtUnfold ==
  \A b \in Ballot : \A v : SafeAt(b, v) = SafeAtRHS(b, v)
<1> SUFFICES ASSUME NEW v
             PROVE  \A b \in Ballot : SafeAt(b, v) = SafeAtRHS(b, v)
  OBVIOUS
<1> DEFINE SADef(g, bb) ==
        \/ bb = 0
        \/ \E Q \in Quorum :
             /\ \A a \in Q : maxBal[a] \geq bb
             /\ \E c \in -1..(bb-1) :
                  /\ (c # -1) => /\ g[c]
                                 /\ \A a \in Q :
                                      \A w \in Value :
                                         VotedFor(a, c, w) => (w = v)
                  /\ \A d \in (c+1)..(bb-1), a \in Q : DidNotVoteIn(a, d)
<1> DEFINE SAf[bb \in Nat] == SADef(SAf, bb)
<1>1. \A b \in Nat : SafeAt(b, v) = SAf[b]
  BY Zenon DEF SafeAt, Ballot
<1>2. SAf = [bb \in Nat |-> SADef(SAf, bb)]
  <2>1. ASSUME NEW n \in Nat, NEW g, NEW h,
               \A i \in 0..(n-1) : g[i] = h[i]
        PROVE  SADef(g, n) = SADef(h, n)
    <3>1. \A c \in -1..(n-1) : (c # -1) => (g[c] = h[c])
      BY <2>1
    <3> QED BY <3>1
  <2> HIDE DEF SADef
  <2> QED BY <2>1, RecursiveFcnOfNat, Isa
<1> HIDE DEF SAf
<1>3. ASSUME NEW b \in Nat
      PROVE  SADef(SAf, b) = SafeAtRHS(b, v)
  <2>1. \A c \in -1..(b-1) : (c # -1) => (SAf[c] = SafeAt(c, v))
    BY <1>1
  <2> QED BY <2>1 DEF SafeAtRHS
<1>4. \A b \in Nat : SafeAt(b, v) = SADef(SAf, b)
  BY <1>1, <1>2, Zenon
<1> QED
  BY <1>3, <1>4 DEF Ballot

LEMMA SafeAtUnfoldP ==
  (\A b \in Ballot : \A v : SafeAt(b, v) = SafeAtRHS(b, v))'
BY SafeAtUnfold, PTL

(***************************************************************************)
(* The next-state relation as a disjunction of ballot actions.             *)
(***************************************************************************)
LEMMA NextIsBallot ==
  Next <=> \E self \in Acceptor, b \in Ballot : BallotAction(self, b)
BY DEF Next, acceptor, BallotAction, IncreaseMaxBal, VoteFor

(***************************************************************************)
(* Monotonicity conditions satisfied by every step; they suffice for the   *)
(* stability of SafeAt.                                                    *)
(***************************************************************************)
MonoStep ==
  /\ \A a \in Acceptor : maxBal'[a] \in Int /\ maxBal'[a] \geq maxBal[a]
  /\ \A a \in Acceptor, c \in Ballot, w \in Value :
        VotedFor(a, c, w)' => (VotedFor(a, c, w) \/ maxBal[a] \leq c)

LEMMA MonoFromNext ==
  ASSUME TypeOK, [Next]_vars
  PROVE  MonoStep
<1>1. CASE UNCHANGED vars
  BY <1>1 DEF vars, MonoStep, TypeOK, Ballot, VotedFor
<1>2. ASSUME NEW self \in Acceptor, NEW b \in Ballot, IncreaseMaxBal(self, b)
      PROVE  MonoStep
  BY <1>2 DEF IncreaseMaxBal, MonoStep, TypeOK, Ballot, VotedFor
<1>3. ASSUME NEW self \in Acceptor, NEW b \in Ballot, NEW v \in Value,
             VoteFor(self, b, v)
      PROVE  MonoStep
  <2>1. \A a \in Acceptor : maxBal'[a] \in Int /\ maxBal'[a] \geq maxBal[a]
    BY <1>3 DEF VoteFor, TypeOK, Ballot
  <2>2. \A a \in Acceptor, c \in Ballot, w \in Value :
          VotedFor(a, c, w)' => (VotedFor(a, c, w) \/ maxBal[a] \leq c)
    BY <1>3 DEF VoteFor, TypeOK, Ballot, VotedFor
  <2> QED BY <2>1, <2>2 DEF MonoStep
<1> QED BY <1>1, <1>2, <1>3, NextIsBallot DEF BallotAction

LEMMA SafeAtStable ==
  ASSUME TypeOK, MonoStep
  PROVE  \A b \in Ballot, v \in Value : SafeAt(b, v) => SafeAt(b, v)'
<1> DEFINE Pst(b) == \A v \in Value : SafeAt(b, v) => SafeAt(b, v)'
<1> DEFINE Rst(n) == \A m \in 0..(n-1) : Pst(m)
<1>1. \A b \in Nat : Rst(b) => Pst(b)
  <2> SUFFICES ASSUME NEW b \in Nat, Rst(b),
                      NEW v \in Value, SafeAt(b, v)
               PROVE  SafeAt(b, v)'
    OBVIOUS
  <2>0. SafeAt(b, v)' = SafeAtRHS(b, v)'
    BY SafeAtUnfoldP DEF Ballot
  <2>1. CASE b = 0
    BY <2>0, <2>1 DEF SafeAtRHS
  <2>2. CASE b # 0
    <3>1. PICK Q \in Quorum :
             /\ \A a \in Q : maxBal[a] \geq b
             /\ \E c \in -1..(b-1) :
                  /\ (c # -1) => /\ SafeAt(c, v)
                                 /\ \A a \in Q :
                                      \A w \in Value :
                                         VotedFor(a, c, w) => (w = v)
                  /\ \A d \in (c+1)..(b-1), a \in Q : DidNotVoteIn(a, d)
      BY <2>2, SafeAtUnfold DEF SafeAtRHS, Ballot
    <3>2. PICK c \in -1..(b-1) :
                  /\ (c # -1) => /\ SafeAt(c, v)
                                 /\ \A a \in Q :
                                      \A w \in Value :
                                         VotedFor(a, c, w) => (w = v)
                  /\ \A d \in (c+1)..(b-1), a \in Q : DidNotVoteIn(a, d)
      BY <3>1
    <3>3. Q \subseteq Acceptor
      BY QA
    <3>4. \A a \in Q : maxBal'[a] \geq b
      BY <3>1, <3>3 DEF MonoStep, TypeOK, Ballot
    <3>5. (c # -1) => SafeAt(c, v)'
      <4> SUFFICES ASSUME c # -1 PROVE SafeAt(c, v)'
        OBVIOUS
      <4>1. c \in 0..(b-1)
        OBVIOUS
      <4>2. Pst(c)
        BY <4>1
      <4> QED BY <4>2, <3>2
    <3>6. (c # -1) => \A a \in Q : \A w \in Value :
                          VotedFor(a, c, w)' => (w = v)
      BY <3>1, <3>2, <3>3 DEF MonoStep, TypeOK, Ballot
    <3>7. \A d \in (c+1)..(b-1), a \in Q : DidNotVoteIn(a, d)'
      BY <3>1, <3>2, <3>3 DEF MonoStep, TypeOK, Ballot, DidNotVoteIn
    <3> QED BY <2>0, <3>4, <3>5, <3>6, <3>7, <2>2 DEF SafeAtRHS
  <2> QED BY <2>1, <2>2
<1>2. Rst(0)
  OBVIOUS
<1>3. \A n \in Nat : Rst(n) => Rst(n+1)
  <2> SUFFICES ASSUME NEW n \in Nat, Rst(n) PROVE Rst(n+1)
    OBVIOUS
  <2>1. Pst(n)
    BY <1>1
  <2>2. \A m \in 0..n : m \in 0..(n-1) \/ m = n
    OBVIOUS
  <2> QED BY <2>1, <2>2
<1> HIDE DEF Pst, Rst
<1>4. \A n \in Nat : Rst(n)
  BY <1>2, <1>3, NatInduction, Isa
<1>5. \A n \in Nat : Pst(n)
  BY <1>1, <1>4
<1> QED BY <1>5 DEF Pst, Ballot

(***************************************************************************)
(* Inductive invariance of VInv.                                           *)
(***************************************************************************)
LEMMA VInvInit == Init => VInv
BY DEF Init, VInv, TypeOK, VInv2, VInv3, VInv4, VotedFor, DidNotVoteIn

LEMMA VInvStep == VInv /\ [Next]_vars => VInv'
<1> SUFFICES ASSUME VInv, [Next]_vars PROVE VInv'
  OBVIOUS
<1>0. TypeOK
  BY DEF VInv
<1>a. MonoStep
  BY <1>0, MonoFromNext
<1>b. \A b \in Ballot, v \in Value : SafeAt(b, v) => SafeAt(b, v)'
  BY <1>0, <1>a, SafeAtStable
<1>1. CASE UNCHANGED vars
  <2>1. votes' = votes /\ maxBal' = maxBal
    BY <1>1 DEF vars
  <2>2. TypeOK'
    BY <2>1, <1>0 DEF TypeOK
  <2>3. VInv2'
    BY <2>1, <1>b DEF VInv, VInv2, VotedFor
  <2>4. VInv3'
    BY <2>1 DEF VInv, VInv3, VotedFor
  <2>5. VInv4'
    BY <2>1 DEF VInv, VInv4, DidNotVoteIn, VotedFor
  <2> QED BY <2>2, <2>3, <2>4, <2>5 DEF VInv
<1>2. ASSUME NEW self \in Acceptor, NEW b \in Ballot, IncreaseMaxBal(self, b)
      PROVE  VInv'
  <2>1. votes' = votes /\ maxBal' = [maxBal EXCEPT ![self] = b]
    BY <1>2 DEF IncreaseMaxBal
  <2>2. TypeOK'
    BY <2>1, <1>0 DEF TypeOK, Ballot
  <2>3. VInv2'
    BY <2>1, <1>b DEF VInv, VInv2, VotedFor
  <2>4. VInv3'
    BY <2>1 DEF VInv, VInv3, VotedFor
  <2>5. VInv4'
    <3> SUFFICES ASSUME NEW a \in Acceptor, NEW c \in Ballot, maxBal'[a] < c
                 PROVE  DidNotVoteIn(a, c)'
      BY DEF VInv4
    <3>1. maxBal[a] < c
      BY <1>2, <2>1, <1>0 DEF IncreaseMaxBal, TypeOK, Ballot
    <3>2. DidNotVoteIn(a, c)
      BY <3>1 DEF VInv, VInv4
    <3> QED BY <3>2, <2>1 DEF DidNotVoteIn, VotedFor
  <2> QED BY <2>2, <2>3, <2>4, <2>5 DEF VInv
<1>3. ASSUME NEW self \in Acceptor, NEW b \in Ballot, NEW v \in Value,
             VoteFor(self, b, v)
      PROVE  VInv'
  <2>1. /\ votes' = [votes EXCEPT ![self] = votes[self] \cup {<<b, v>>}]
        /\ maxBal' = [maxBal EXCEPT ![self] = b]
    BY <1>3 DEF VoteFor
  <2>2. \A a \in Acceptor : \A c, w :
           VotedFor(a, c, w)' <=> (VotedFor(a, c, w) \/ (a = self /\ c = b /\ w = v))
    BY <2>1, <1>0 DEF TypeOK, VotedFor
  <2>3. TypeOK'
    BY <2>1, <1>0 DEF TypeOK, Ballot
  <2>4. VInv2'
    <3> SUFFICES ASSUME NEW a \in Acceptor, NEW c \in Ballot, NEW w \in Value,
                        VotedFor(a, c, w)'
                 PROVE  SafeAt(c, w)'
      BY DEF VInv2
    <3>1. CASE VotedFor(a, c, w)
      BY <3>1, <1>b DEF VInv, VInv2
    <3>2. CASE a = self /\ c = b /\ w = v
      BY <3>2, <1>3, <1>b DEF VoteFor
    <3> QED BY <3>1, <3>2, <2>2
  <2>5. VInv3'
    <3> SUFFICES ASSUME NEW a1 \in Acceptor, NEW a2 \in Acceptor, NEW c \in Ballot,
                        NEW v1 \in Value, NEW v2 \in Value,
                        VotedFor(a1, c, v1)', VotedFor(a2, c, v2)'
                 PROVE  v1 = v2
      BY DEF VInv3
    <3>1. CASE VotedFor(a1, c, v1) /\ VotedFor(a2, c, v2)
      BY <3>1 DEF VInv, VInv3
    <3>2. CASE VotedFor(a1, c, v1) /\ (a2 = self /\ c = b /\ v2 = v)
      BY <3>2, <1>3, Zenon DEF VoteFor, DidNotVoteIn
    <3>3. CASE (a1 = self /\ c = b /\ v1 = v) /\ VotedFor(a2, c, v2)
      BY <3>3, <1>3, Zenon DEF VoteFor, DidNotVoteIn
    <3>4. CASE (a1 = self /\ c = b /\ v1 = v) /\ (a2 = self /\ c = b /\ v2 = v)
      BY <3>4
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <2>2
  <2>6. VInv4'
    <3> SUFFICES ASSUME NEW a \in Acceptor, NEW c \in Ballot, maxBal'[a] < c
                 PROVE  DidNotVoteIn(a, c)'
      BY DEF VInv4
    <3>1. CASE a = self
      <4>1. b < c /\ maxBal[self] \leq b
        BY <3>1, <2>1, <1>3, <1>0 DEF VoteFor, TypeOK, Ballot
      <4>2. DidNotVoteIn(self, c)
        BY <4>1, <1>0 DEF VInv, VInv4, TypeOK, Ballot
      <4> QED BY <4>1, <4>2, <2>2, <3>1 DEF DidNotVoteIn
    <3>2. CASE a # self
      <4>1. maxBal[a] < c
        BY <3>2, <2>1, <1>0 DEF TypeOK
      <4>2. DidNotVoteIn(a, c)
        BY <4>1 DEF VInv, VInv4
      <4> QED BY <4>2, <2>2, <3>2 DEF DidNotVoteIn
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>3, <2>4, <2>5, <2>6 DEF VInv
<1> QED BY <1>1, <1>2, <1>3, NextIsBallot DEF BallotAction

LEMMA VInvSpec == Spec => []VInv
BY VInvInit, VInvStep, PTL DEF Spec

(***************************************************************************)
(* At most one value is chosen.                                            *)
(***************************************************************************)
OneChosen == \A v1, v2 \in chosen : v1 = v2

LEMMA SafeAtChosen ==
  ASSUME NEW b1 \in Ballot, NEW v1 \in Value, ChosenIn(b1, v1)
  PROVE  \A c \in Ballot, w \in Value : (b1 < c /\ SafeAt(c, w)) => (w = v1)
<1> DEFINE Pch(c) == \A w \in Value : (b1 < c /\ SafeAt(c, w)) => (w = v1)
<1> DEFINE Rch(n) == \A m \in 0..(n-1) : Pch(m)
<1>0. PICK Q1 \in Quorum : \A a \in Q1 : VotedFor(a, b1, v1)
  BY DEF ChosenIn
<1>1. \A c \in Nat : Rch(c) => Pch(c)
  <2> SUFFICES ASSUME NEW c \in Nat, Rch(c), NEW w \in Value, b1 < c,
                      SafeAt(c, w)
               PROVE  w = v1
    OBVIOUS
  <2>1. c # 0
    BY DEF Ballot
  <2>2. PICK Q \in Quorum :
             /\ \A a \in Q : maxBal[a] \geq c
             /\ \E cc \in -1..(c-1) :
                  /\ (cc # -1) => /\ SafeAt(cc, w)
                                  /\ \A a \in Q :
                                       \A x \in Value :
                                          VotedFor(a, cc, x) => (x = w)
                  /\ \A d \in (cc+1)..(c-1), a \in Q : DidNotVoteIn(a, d)
    BY <2>1, SafeAtUnfold DEF SafeAtRHS, Ballot
  <2>3. PICK cc \in -1..(c-1) :
                  /\ (cc # -1) => /\ SafeAt(cc, w)
                                  /\ \A a \in Q :
                                       \A x \in Value :
                                          VotedFor(a, cc, x) => (x = w)
                  /\ \A d \in (cc+1)..(c-1), a \in Q : DidNotVoteIn(a, d)
    BY <2>2
  <2>4. PICK a \in Acceptor : a \in Q /\ a \in Q1
    BY QuorumInter
  <2>5. VotedFor(a, b1, v1)
    BY <2>4, <1>0
  <2>6. CASE cc < b1
    <3>1. b1 \in (cc+1)..(c-1)
      BY <2>6 DEF Ballot
    <3>2. DidNotVoteIn(a, b1)
      BY <3>1, <2>3, <2>4
    <3> QED BY <3>2, <2>5 DEF DidNotVoteIn
  <2>7. CASE cc = b1
    <3>1. cc # -1
      BY <2>7 DEF Ballot
    <3> QED BY <3>1, <2>3, <2>4, <2>5, <2>7
  <2>8. CASE cc > b1
    <3>1. cc # -1 /\ cc \in 0..(c-1)
      BY <2>8 DEF Ballot
    <3>2. Pch(cc)
      BY <3>1
    <3>3. SafeAt(cc, w)
      BY <3>1, <2>3
    <3> QED BY <3>2, <3>3, <2>8
  <2> QED BY <2>6, <2>7, <2>8 DEF Ballot
<1>2. Rch(0)
  OBVIOUS
<1>3. \A n \in Nat : Rch(n) => Rch(n+1)
  <2> SUFFICES ASSUME NEW n \in Nat, Rch(n) PROVE Rch(n+1)
    OBVIOUS
  <2>1. Pch(n)
    BY <1>1
  <2>2. \A m \in 0..n : m \in 0..(n-1) \/ m = n
    OBVIOUS
  <2> QED BY <2>1, <2>2
<1> HIDE DEF Pch, Rch
<1>4. \A n \in Nat : Rch(n)
  BY <1>2, <1>3, NatInduction, Isa
<1>5. \A n \in Nat : Pch(n)
  BY <1>1, <1>4
<1> QED BY <1>5 DEF Pch, Ballot

LEMMA OneChosenThm == VInv => OneChosen
<1> SUFFICES ASSUME VInv, NEW v1 \in chosen, NEW v2 \in chosen PROVE v1 = v2
  BY DEF OneChosen
<1>1. PICK b1 \in Ballot : ChosenIn(b1, v1)
  BY DEF chosen
<1>2. PICK b2 \in Ballot : ChosenIn(b2, v2)
  BY DEF chosen
<1>3. v1 \in Value /\ v2 \in Value
  BY DEF chosen
<1>4. PICK Q1 \in Quorum : \A a \in Q1 : VotedFor(a, b1, v1)
  BY <1>1 DEF ChosenIn
<1>5. PICK Q2 \in Quorum : \A a \in Q2 : VotedFor(a, b2, v2)
  BY <1>2 DEF ChosenIn
<1>6. CASE b1 = b2
  <2>1. PICK a \in Acceptor : a \in Q1 /\ a \in Q2
    BY QuorumInter
  <2>2. VotedFor(a, b1, v1) /\ VotedFor(a, b1, v2)
    BY <2>1, <1>4, <1>5, <1>6
  <2> QED BY <2>2, <1>3 DEF VInv, VInv3
<1>7. CASE b1 < b2
  <2>1. PICK a \in Acceptor : a \in Q2 /\ a \in Q2
    BY QuorumInter
  <2>3. SafeAt(b2, v2)
    BY <2>1, <1>3, <1>5 DEF VInv, VInv2
  <2> QED BY <2>3, <1>1, <1>3, <1>7, SafeAtChosen
<1>8. CASE b2 < b1
  <2>1. PICK a \in Acceptor : a \in Q1 /\ a \in Q1
    BY QuorumInter
  <2>3. SafeAt(b1, v1)
    BY <2>1, <1>3, <1>4 DEF VInv, VInv2
  <2> QED BY <2>3, <1>2, <1>3, <1>8, SafeAtChosen
<1> QED BY <1>6, <1>7, <1>8 DEF Ballot

(***************************************************************************)
(* Refinement of the Consensus specification.                              *)
(***************************************************************************)
LEMMA ChosenInit == Init => C!Init
<1> SUFFICES ASSUME Init PROVE chosen = {}
  BY DEF C!Init
<1>1. \A v \in Value, b \in Ballot : ~ChosenIn(b, v)
  <2> SUFFICES ASSUME NEW v \in Value, NEW b \in Ballot, ChosenIn(b, v)
               PROVE  FALSE
    OBVIOUS
  <2>1. PICK Q \in Quorum : \A a \in Q : VotedFor(a, b, v)
    BY DEF ChosenIn
  <2>2. PICK a \in Acceptor : a \in Q /\ a \in Q
    BY QuorumInter
  <2> QED BY <2>1, <2>2 DEF Init, VotedFor
<1> QED BY <1>1 DEF chosen

LEMMA VotesGrow ==
  ASSUME TypeOK, [Next]_vars
  PROVE  \A a \in Acceptor, c \in Ballot, w \in Value :
            VotedFor(a, c, w) => VotedFor(a, c, w)'
<1>1. CASE UNCHANGED vars
  BY <1>1 DEF vars, VotedFor
<1>2. ASSUME NEW self \in Acceptor, NEW b \in Ballot, IncreaseMaxBal(self, b)
      PROVE  \A a \in Acceptor, c \in Ballot, w \in Value :
                VotedFor(a, c, w) => VotedFor(a, c, w)'
  BY <1>2 DEF IncreaseMaxBal, VotedFor
<1>3. ASSUME NEW self \in Acceptor, NEW b \in Ballot, NEW v \in Value,
             VoteFor(self, b, v)
      PROVE  \A a \in Acceptor, c \in Ballot, w \in Value :
                VotedFor(a, c, w) => VotedFor(a, c, w)'
  BY <1>3 DEF VoteFor, VotedFor, TypeOK
<1> QED BY <1>1, <1>2, <1>3, NextIsBallot DEF BallotAction

LEMMA RefineStep == VInv /\ OneChosen' /\ [Next]_vars => [C!Next]_C!vars
<1> SUFFICES ASSUME VInv, OneChosen', [Next]_vars PROVE [C!Next]_C!vars
  OBVIOUS
<1>0. TypeOK
  BY DEF VInv
<1>1. \A a \in Acceptor, c \in Ballot, w \in Value :
         VotedFor(a, c, w) => VotedFor(a, c, w)'
  BY <1>0, VotesGrow
<1>2. chosen \subseteq chosen'
  <2> SUFFICES ASSUME NEW v \in chosen PROVE v \in chosen'
    OBVIOUS
  <2>1. PICK b \in Ballot : ChosenIn(b, v)
    BY DEF chosen
  <2>2. PICK Q \in Quorum : \A a \in Q : VotedFor(a, b, v)
    BY <2>1 DEF ChosenIn
  <2>3. Q \subseteq Acceptor
    BY QA
  <2>4. v \in Value
    BY DEF chosen
  <2>5. \A a \in Q : VotedFor(a, b, v)'
    BY <2>2, <2>3, <2>4, <1>1
  <2>6. ChosenIn(b, v)'
    BY <2>5 DEF ChosenIn
  <2> QED BY <2>4, <2>6 DEF chosen
<1>3. CASE chosen' = chosen
  BY <1>3 DEF C!vars
<1>4. CASE chosen' # chosen
  <2>1. PICK v \in chosen' : v \notin chosen
    BY <1>2, <1>4
  <2>2. chosen = {}
    BY <2>1, <1>2 DEF OneChosen
  <2>3. chosen' = {v}
    BY <2>1 DEF OneChosen
  <2>4. v \in Value
    BY <2>1 DEF chosen
  <2> QED BY <2>2, <2>3, <2>4 DEF C!Next
<1> QED BY <1>3, <1>4

(***************************************************************************)
(* Liveness: definitions.                                                  *)
(*                                                                         *)
(* Fix the quorum Q and ballot b given by LiveAssumption (LAQ(Q, b) is its *)
(* body).  Acceptors in Q never exceed ballot b, so MaxLe(Q, b) is         *)
(* invariant.  Phase 1: by weak fairness every a \in Q eventually has      *)
(* maxBal[a] >= b forever.  Phase 2: then a safe value exists for b, so by *)
(* weak fairness every a \in Q eventually votes in b forever.  The finite  *)
(* conjunctions over Q are obtained by FS_Induction.  Once all of Q voted  *)
(* in b, some value is chosen forever, so ENABLED <<C!Next>>_C!vars is     *)
(* eventually always false and WF_C!vars(C!Next) holds.                    *)
(*                                                                         *)
(* Temporal formulas that must be instantiated under quantifiers are       *)
(* wrapped in operators (WFBA, ENBA, MLH, P1H, ...): the first-order       *)
(* backends instantiate them while hidden, and PTL steps unfold them.      *)
(***************************************************************************)
LAQ(Q, b) ==
  /\ \A self \in Q : WF_vars(BallotAction(self, b))
  /\ [] [\A self \in Q : \A c \in Ballot :
            (c > b) => ~ BallotAction(self, c)]_vars

ConstrQ(Q, b) ==
  \A self \in Q : \A c \in Ballot : (c > b) => ~ BallotAction(self, c)

WFBA(self, b) == WF_vars(BallotAction(self, b))

ENBA(self, b) == ENABLED <<BallotAction(self, b)>>_vars

GeqA(a, b) == maxBal[a] \geq b

AllGeq(Q, b) == \A a \in Q : GeqA(a, b)

MaxLe(Q, b) == \A a \in Q : maxBal[a] \leq b

VotedIn(a, b) == \E v \in Value : VotedFor(a, b, v)

AllVoted(Q, b) == \A a \in Q : VotedIn(a, b)

EvChosen == <>[](chosen # {})

MLH(Q, b) == Spec /\ LAQ(Q, b) => []MaxLe(Q, b)

P1H(Q, b, a) == Spec /\ LAQ(Q, b) => <>[]GeqA(a, b)

P1A(Q, b) == Spec /\ LAQ(Q, b) => <>[]AllGeq(Q, b)

P2H(Q, b, a) == Spec /\ LAQ(Q, b) => <>[]VotedIn(a, b)

P2A(Q, b) == Spec /\ LAQ(Q, b) => <>[]AllVoted(Q, b)

CEv(Q, b) == Spec /\ LAQ(Q, b) => EvChosen

(***************************************************************************)
(* Liveness: action-level and state-level facts.                           *)
(***************************************************************************)
LEMMA LAQInst ==
  ASSUME NEW Q, NEW b, NEW a \in Q
  PROVE  LAQ(Q, b) => WFBA(a, b)
<1>1. LAQ(Q, b) => \A self \in Q : WFBA(self, b)
  BY Isa DEF LAQ, WFBA
<1> QED BY <1>1

LEMMA LAQConstr ==
  ASSUME NEW Q, NEW b
  PROVE  LAQ(Q, b) => [][ConstrQ(Q, b)]_vars
BY Isa DEF LAQ, ConstrQ

LEMMA EnabledIncrease ==
  ASSUME NEW a \in Acceptor, NEW b \in Ballot, TypeOK, ~(maxBal[a] \geq b)
  PROVE  ENBA(a, b)
<1>1. [maxBal EXCEPT ![a] = b] # maxBal
  BY DEF TypeOK, Ballot
<1>2. b > maxBal[a]
  BY DEF TypeOK, Ballot
<1> QED BY <1>1, <1>2, ExpandENABLED, Zenon
        DEF ENBA, BallotAction, IncreaseMaxBal, VoteFor, vars

LEMMA EnabledVote ==
  ASSUME NEW a \in Acceptor, NEW b \in Ballot, NEW v \in Value, TypeOK,
         maxBal[a] \leq b, DidNotVoteIn(a, b),
         \A p \in Acceptor \ {a} : \A w \in Value : VotedFor(p, b, w) => (w = v),
         SafeAt(b, v)
  PROVE  ENBA(a, b)
<1>1. [votes EXCEPT ![a] = votes[a] \cup {<<b, v>>}] # votes
  BY DEF TypeOK, DidNotVoteIn, VotedFor
<1> QED BY <1>1, ExpandENABLED, Zenon
        DEF ENBA, BallotAction, IncreaseMaxBal, VoteFor, vars

LEMMA NotEnabledC ==
  chosen # {} => ~ENABLED <<C!Next>>_C!vars
BY ExpandENABLED DEF C!Next, C!vars, chosen, ChosenIn, VotedFor

LEMMA MaxBallotLemma ==
  ASSUME NEW Q, NEW b \in Nat
  PROVE  \E c \in -1..(b-1) :
           /\ (c # -1) => \E a \in Q, w \in Value : VotedFor(a, c, w)
           /\ \A d \in (c+1)..(b-1), a \in Q : DidNotVoteIn(a, d)
<1> DEFINE Pmb(k) ==
       \E c \in -1..(k-1) :
          /\ (c # -1) => \E a \in Q, w \in Value : VotedFor(a, c, w)
          /\ \A d \in (c+1)..(k-1), a \in Q : DidNotVoteIn(a, d)
<1>1. Pmb(0)
  <2>1. -1 \in -1..(0-1) /\ (0..(0-1)) = {}
    OBVIOUS
  <2> QED BY <2>1
<1>2. \A k \in Nat : Pmb(k) => Pmb(k+1)
  <2> SUFFICES ASSUME NEW k \in Nat, Pmb(k) PROVE Pmb(k+1)
    OBVIOUS
  <2>1. CASE \E a \in Q, w \in Value : VotedFor(a, k, w)
    <3>1. k \in -1..((k+1)-1) /\ k # -1
      OBVIOUS
    <3>2. ((k+1)..((k+1)-1)) = {}
      OBVIOUS
    <3> QED BY <2>1, <3>1, <3>2
  <2>2. CASE ~\E a \in Q, w \in Value : VotedFor(a, k, w)
    <3>1. PICK c \in -1..(k-1) :
             /\ (c # -1) => \E a \in Q, w \in Value : VotedFor(a, c, w)
             /\ \A d \in (c+1)..(k-1), a \in Q : DidNotVoteIn(a, d)
      OBVIOUS
    <3>2. c \in -1..((k+1)-1)
      OBVIOUS
    <3>3. \A d \in (c+1)..((k+1)-1), a \in Q : DidNotVoteIn(a, d)
      <4> SUFFICES ASSUME NEW d \in (c+1)..((k+1)-1), NEW a \in Q
                   PROVE  DidNotVoteIn(a, d)
        OBVIOUS
      <4>1. CASE d = k
        BY <4>1, <2>2 DEF DidNotVoteIn
      <4>2. CASE d # k
        <5>1. d \in (c+1)..(k-1)
          BY <4>2
        <5> QED BY <5>1, <3>1
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>1, <3>2, <3>3
  <2> QED BY <2>1, <2>2
<1> HIDE DEF Pmb
<1>3. \A k \in Nat : Pmb(k)
  BY <1>1, <1>2, NatInduction, Isa
<1> QED BY <1>3 DEF Pmb

LEMMA SafeAtExists ==
  ASSUME VInv, NEW Q \in Quorum, NEW b \in Ballot, AllGeq(Q, b)
  PROVE  \E v \in Value : SafeAt(b, v)
<1>1. CASE b = 0
  <2>1. PICK v \in Value : TRUE
    BY SomeValue
  <2>2. SafeAtRHS(b, v)
    BY <1>1 DEF SafeAtRHS
  <2>3. SafeAt(b, v)
    BY <2>2, SafeAtUnfold
  <2> QED BY <2>3
<1>2. CASE b # 0
  <2>0. Q \subseteq Acceptor
    BY QA
  <2>1. PICK c \in -1..(b-1) :
          /\ (c # -1) => \E a \in Q, w \in Value : VotedFor(a, c, w)
          /\ \A d \in (c+1)..(b-1), a \in Q : DidNotVoteIn(a, d)
    BY MaxBallotLemma DEF Ballot
  <2>2. CASE c = -1
    <3>1. PICK v \in Value : TRUE
      BY SomeValue
    <3>2. SafeAtRHS(b, v)
      BY <1>2, <2>1, <2>2 DEF SafeAtRHS, AllGeq, GeqA
    <3>3. SafeAt(b, v)
      BY <3>2, SafeAtUnfold
    <3> QED BY <3>3
  <2>3. CASE c # -1
    <3>1. PICK a0 \in Q, w0 \in Value : VotedFor(a0, c, w0)
      BY <2>1, <2>3
    <3>2. c \in Ballot
      BY <2>3 DEF Ballot
    <3>3. SafeAt(c, w0)
      BY <3>1, <3>2, <2>0 DEF VInv, VInv2
    <3>4. \A a \in Q : \A w \in Value : VotedFor(a, c, w) => (w = w0)
      BY <3>1, <3>2, <2>0 DEF VInv, VInv3
    <3>5. SafeAtRHS(b, w0)
      BY <1>2, <2>1, <2>3, <3>3, <3>4 DEF SafeAtRHS, AllGeq, GeqA
    <3>6. SafeAt(b, w0)
      BY <3>5, SafeAtUnfold
    <3> QED BY <3>6
  <2> QED BY <2>2, <2>3
<1> QED BY <1>1, <1>2

LEMMA SafeValueExists ==
  ASSUME VInv, NEW Q \in Quorum, NEW b \in Ballot, AllGeq(Q, b),
         NEW a \in Acceptor
  PROVE  \E v \in Value : /\ SafeAt(b, v)
                          /\ \A p \in Acceptor \ {a} : \A w \in Value :
                                VotedFor(p, b, w) => (w = v)
<1>1. CASE \E p \in Acceptor, w \in Value : VotedFor(p, b, w)
  <2>1. PICK p \in Acceptor, w0 \in Value : VotedFor(p, b, w0)
    BY <1>1
  <2>2. SafeAt(b, w0)
    BY <2>1 DEF VInv, VInv2
  <2>3. \A q \in Acceptor \ {a} : \A w \in Value : VotedFor(q, b, w) => (w = w0)
    BY <2>1 DEF VInv, VInv3
  <2> QED BY <2>2, <2>3
<1>2. CASE ~\E p \in Acceptor, w \in Value : VotedFor(p, b, w)
  <2>1. PICK v \in Value : SafeAt(b, v)
    BY SafeAtExists
  <2> QED BY <1>2, <2>1
<1> QED BY <1>1, <1>2

LEMMA EnabledPhase2 ==
  ASSUME NEW Q \in Quorum, NEW b \in Ballot, NEW a \in Q,
         VInv, MaxLe(Q, b), AllGeq(Q, b), ~VotedIn(a, b)
  PROVE  ENBA(a, b)
<1>0. a \in Acceptor
  BY QA
<1>1. PICK v \in Value : /\ SafeAt(b, v)
                         /\ \A p \in Acceptor \ {a} : \A w \in Value :
                               VotedFor(p, b, w) => (w = v)
  BY <1>0, SafeValueExists
<1>2. maxBal[a] \leq b
  BY DEF MaxLe
<1>3. DidNotVoteIn(a, b)
  BY DEF VotedIn, DidNotVoteIn
<1>4. TypeOK
  BY DEF VInv
<1> QED BY <1>0, <1>1, <1>2, <1>3, <1>4, EnabledVote

(***************************************************************************)
(* Liveness: temporal reasoning.                                           *)
(***************************************************************************)
LEMMA MaxLeInv ==
  ASSUME NEW Q \in Quorum, NEW b \in Ballot
  PROVE  MLH(Q, b)
<1>0. Q \subseteq Acceptor
  BY QA
<1>1. Init => MaxLe(Q, b)
  BY <1>0 DEF Init, MaxLe, Ballot
<1>2. VInv /\ MaxLe(Q, b) /\ [Next]_vars /\ [ConstrQ(Q, b)]_vars
        => MaxLe(Q, b)'
  <2> SUFFICES ASSUME VInv, MaxLe(Q, b), [Next]_vars, [ConstrQ(Q, b)]_vars
               PROVE  MaxLe(Q, b)'
    OBVIOUS
  <2>1. CASE UNCHANGED vars
    BY <2>1 DEF vars, MaxLe
  <2>2. CASE Next /\ ConstrQ(Q, b)
    <3>1. PICK self \in Acceptor, c \in Ballot : BallotAction(self, c)
      BY <2>2, NextIsBallot
    <3>2. maxBal' = [maxBal EXCEPT ![self] = c]
      BY <3>1 DEF BallotAction, IncreaseMaxBal, VoteFor
    <3>3. self \in Q => c \leq b
      BY <3>1, <2>2 DEF ConstrQ, Ballot
    <3> QED BY <3>2, <3>3, <1>0 DEF MaxLe, VInv, TypeOK, Ballot
  <2> QED BY <2>1, <2>2
<1>3. LAQ(Q, b) => [][ConstrQ(Q, b)]_vars
  BY LAQConstr
<1> QED BY <1>1, <1>2, <1>3, VInvSpec, PTL DEF Spec, MLH

LEMMA Phase1One ==
  ASSUME NEW Q \in Quorum, NEW b \in Ballot, NEW a \in Q
  PROVE  P1H(Q, b, a)
<1>0. a \in Acceptor
  BY QA
<1>1. VInv /\ ~GeqA(a, b) => ENBA(a, b)
  BY <1>0, EnabledIncrease DEF VInv, GeqA
<1>2. VInv /\ <<BallotAction(a, b)>>_vars => GeqA(a, b)'
  BY <1>0 DEF VInv, TypeOK, BallotAction, IncreaseMaxBal, VoteFor, GeqA, Ballot
<1>3. VInv /\ GeqA(a, b) /\ [Next]_vars => GeqA(a, b)'
  BY <1>0, MonoFromNext DEF VInv, MonoStep, GeqA, TypeOK, Ballot
<1>4. LAQ(Q, b) => WFBA(a, b)
  BY LAQInst
<1> QED BY <1>1, <1>2, <1>3, <1>4, VInvSpec, PTL DEF Spec, WFBA, ENBA, P1H

LEMMA Phase1All ==
  ASSUME NEW Q \in Quorum, NEW b \in Ballot
  PROVE  P1A(Q, b)
<1> DEFINE Ind1(T) == Spec /\ LAQ(Q, b) => <>[]AllGeq(T, b)
<1>0. IsFiniteSet(Q)
  BY QA, AcceptorFinite, FS_Subset
<1>1. ASSUME NEW a \in Q PROVE P1H(Q, b, a)
  BY Phase1One
<1>2. Ind1({})
  <2>1. AllGeq({}, b)
    BY DEF AllGeq
  <2> QED BY <2>1, PTL
<1>3. ASSUME NEW T \in SUBSET Q, IsFiniteSet(T), NEW z \in Q \ T
      PROVE  Ind1(T) => Ind1(T \cup {z})
  <2>1. P1H(Q, b, z)
    BY <1>1
  <2>2. AllGeq(T, b) /\ GeqA(z, b) => AllGeq(T \cup {z}, b)
    BY DEF AllGeq
  <2> QED BY <2>1, <2>2, PTL DEF P1H
<1> HIDE DEF Ind1
<1>4. ASSUME NEW T \in SUBSET Q, IsFiniteSet(T), Ind1(T), NEW z \in Q \ T
      PROVE  Ind1(T \cup {z})
  BY <1>3, <1>4
<1>5. Ind1(Q)
  BY <1>0, <1>2, <1>4, FS_Induction, Isa
<1> QED BY <1>5 DEF Ind1, P1A

LEMMA Phase2One ==
  ASSUME NEW Q \in Quorum, NEW b \in Ballot, NEW a \in Q
  PROVE  P2H(Q, b, a)
<1>0. a \in Acceptor
  BY QA
<1>1. VInv /\ MaxLe(Q, b) /\ AllGeq(Q, b) /\ ~VotedIn(a, b) => ENBA(a, b)
  BY EnabledPhase2
<1>2. VInv /\ AllGeq(Q, b) /\ <<BallotAction(a, b)>>_vars => VotedIn(a, b)'
  <2> SUFFICES ASSUME VInv, AllGeq(Q, b), <<BallotAction(a, b)>>_vars
               PROVE  VotedIn(a, b)'
    OBVIOUS
  <2>1. ~IncreaseMaxBal(a, b)
    BY <1>0 DEF AllGeq, GeqA, IncreaseMaxBal, VInv, TypeOK, Ballot
  <2>2. PICK v \in Value : VoteFor(a, b, v)
    BY <2>1 DEF BallotAction
  <2> QED BY <2>2, <1>0 DEF VoteFor, VotedIn, VotedFor, VInv, TypeOK
<1>3. VInv /\ VotedIn(a, b) /\ [Next]_vars => VotedIn(a, b)'
  BY <1>0, VotesGrow DEF VInv, VotedIn
<1>4. LAQ(Q, b) => WFBA(a, b)
  BY LAQInst
<1>5. MLH(Q, b)
  BY MaxLeInv
<1>6. P1A(Q, b)
  BY Phase1All
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, VInvSpec, PTL
        DEF Spec, WFBA, ENBA, MLH, P1A, P2H

LEMMA Phase2All ==
  ASSUME NEW Q \in Quorum, NEW b \in Ballot
  PROVE  P2A(Q, b)
<1> DEFINE Ind2(T) == Spec /\ LAQ(Q, b) => <>[]AllVoted(T, b)
<1>0. IsFiniteSet(Q)
  BY QA, AcceptorFinite, FS_Subset
<1>1. ASSUME NEW a \in Q PROVE P2H(Q, b, a)
  BY Phase2One
<1>2. Ind2({})
  <2>1. AllVoted({}, b)
    BY DEF AllVoted
  <2> QED BY <2>1, PTL
<1>3. ASSUME NEW T \in SUBSET Q, IsFiniteSet(T), NEW z \in Q \ T
      PROVE  Ind2(T) => Ind2(T \cup {z})
  <2>1. P2H(Q, b, z)
    BY <1>1
  <2>2. AllVoted(T, b) /\ VotedIn(z, b) => AllVoted(T \cup {z}, b)
    BY DEF AllVoted
  <2> QED BY <2>1, <2>2, PTL DEF P2H
<1> HIDE DEF Ind2
<1>4. ASSUME NEW T \in SUBSET Q, IsFiniteSet(T), Ind2(T), NEW z \in Q \ T
      PROVE  Ind2(T \cup {z})
  BY <1>3, <1>4
<1>5. Ind2(Q)
  BY <1>0, <1>2, <1>4, FS_Induction, Isa
<1> QED BY <1>5 DEF Ind2, P2A

LEMMA ChosenEventually ==
  ASSUME NEW Q \in Quorum, NEW b \in Ballot
  PROVE  CEv(Q, b)
<1>1. VInv /\ AllVoted(Q, b) => chosen # {}
  <2> SUFFICES ASSUME VInv, AllVoted(Q, b) PROVE chosen # {}
    OBVIOUS
  <2>0. Q \subseteq Acceptor
    BY QA
  <2>1. PICK a0 \in Acceptor : a0 \in Q /\ a0 \in Q
    BY QuorumInter
  <2>2. PICK v0 \in Value : VotedFor(a0, b, v0)
    BY <2>1 DEF AllVoted, VotedIn
  <2>3. \A a \in Q : VotedFor(a, b, v0)
    <3> SUFFICES ASSUME NEW a \in Q PROVE VotedFor(a, b, v0)
      OBVIOUS
    <3>1. PICK w \in Value : VotedFor(a, b, w)
      BY DEF AllVoted, VotedIn
    <3>2. w = v0
      BY <3>1, <2>2, <2>0 DEF VInv, VInv3
    <3> QED BY <3>1, <3>2
  <2>4. ChosenIn(b, v0)
    BY <2>3 DEF ChosenIn
  <2> QED BY <2>4 DEF chosen
<1>2. P2A(Q, b)
  BY Phase2All
<1> QED BY <1>1, <1>2, VInvSpec, PTL DEF Spec, EvChosen, P2A, CEv
\* END AGENT HELPERS

THEOREM VInv3 => VInv1
\* BEGIN AGENT PROOF tlaplus_examples_byzpaxos/VoteProof_VInv1.tla
BY DEF VInv1, VInv3
\* END AGENT PROOF tlaplus_examples_byzpaxos/VoteProof_VInv1.tla

THEOREM VT2 == Spec => []VInv
\* BEGIN AGENT PROOF tlaplus_examples_byzpaxos/VoteProof_VT2.tla
BY VInvSpec
\* END AGENT PROOF tlaplus_examples_byzpaxos/VoteProof_VT2.tla

THEOREM VT3 == Spec => C!Spec
\* BEGIN AGENT PROOF tlaplus_examples_byzpaxos/VoteProof_VT3.tla
<1>1. Spec => []VInv
  BY VT2
<1>2. VInv => OneChosen
  BY OneChosenThm
<1>3. Init => C!Init
  BY ChosenInit
<1>4. VInv /\ OneChosen' /\ [Next]_vars => [C!Next]_C!vars
  BY RefineStep
<1> QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF Spec, C!Spec
\* END AGENT PROOF tlaplus_examples_byzpaxos/VoteProof_VT3.tla

THEOREM Liveness == LiveSpec => C!LiveSpec
\* BEGIN AGENT PROOF tlaplus_examples_byzpaxos/VoteProof_Liveness.tla
<1>1. \A Q \in Quorum, b \in Ballot : CEv(Q, b)
  BY ChosenEventually
<1>2. LiveAssumption => \E Q \in Quorum, b \in Ballot : LAQ(Q, b)
  BY Isa DEF LiveAssumption, LAQ
<1>3. LiveSpec => EvChosen
  BY <1>1, <1>2 DEF LiveSpec, CEv
<1>4. chosen # {} => ~ENABLED <<C!Next>>_C!vars
  BY NotEnabledC
<1>5. Spec => C!Spec
  BY VT3
<1> QED BY <1>3, <1>4, <1>5, PTL DEF LiveSpec, C!LiveSpec, EvChosen
\* END AGENT PROOF tlaplus_examples_byzpaxos/VoteProof_Liveness.tla
====
