---- MODULE bosco ----
EXTENDS boscoDefs

\* BEGIN AGENT HELPERS
LOCAL BoscoFS == INSTANCE FiniteSetTheorems
LOCAL BoscoTL == INSTANCE TLAPS

(***************************************************************************)
(* Bridges between the instance-prefixed and local FiniteSets operators.   *)
(***************************************************************************)
LEMMA BoscoCardBridge == \A S : BoscoFS!Cardinality(S) = Cardinality(S)
  BY BoscoTL!Zenon DEF BoscoFS!Cardinality, Cardinality

LEMMA BoscoFinBridge == \A S : BoscoFS!IsFiniteSet(S) <=> IsFiniteSet(S)
  BY BoscoTL!SMTT("r10") DEF BoscoFS!IsFiniteSet, IsFiniteSet

LEMMA BoscoCardNat ==
  ASSUME NEW S, IsFiniteSet(S)
  PROVE  Cardinality(S) \in Nat
  BY BoscoFS!FS_CardinalityType, BoscoCardBridge, BoscoFinBridge, BoscoTL!SMTT("r10")

LEMMA BoscoEmptyCard == Cardinality({}) = 0
  BY BoscoFS!FS_EmptySet, BoscoCardBridge, BoscoTL!SMTT("r10")

LEMMA BoscoSubsetCard ==
  ASSUME NEW S, IsFiniteSet(S), NEW X, X \subseteq S
  PROVE  IsFiniteSet(X) /\ Cardinality(X) <= Cardinality(S)
  BY BoscoFS!FS_Subset, BoscoCardBridge, BoscoFinBridge, BoscoTL!SMTT("r10")

LEMMA BoscoUnionCard ==
  ASSUME NEW S, IsFiniteSet(S), NEW X, IsFiniteSet(X)
  PROVE  /\ IsFiniteSet(S \cup X)
         /\ Cardinality(S \cup X) <= Cardinality(S) + Cardinality(X)
         /\ S \cap X = {} => Cardinality(S \cup X) = Cardinality(S) + Cardinality(X)
  <1>1. /\ IsFiniteSet(S \cup X)
        /\ Cardinality(S \cup X) =
             Cardinality(S) + Cardinality(X) - Cardinality(S \cap X)
    BY BoscoFS!FS_Union, BoscoCardBridge, BoscoFinBridge, BoscoTL!SMTT("r10")
  <1>2. IsFiniteSet(S \cap X)
    BY BoscoFS!FS_Intersection, BoscoFinBridge, BoscoTL!SMTT("r10")
  <1>3. /\ Cardinality(S) \in Nat
        /\ Cardinality(X) \in Nat
        /\ Cardinality(S \cap X) \in Nat
    BY <1>2, BoscoCardNat, BoscoTL!SMTT("r10")
  <1>4. S \cap X = {} => Cardinality(S \cap X) = 0
    BY BoscoEmptyCard, BoscoTL!SMTT("r10")
  <1>. QED BY <1>1, <1>3, <1>4, BoscoTL!SMTT("r10")

LEMMA BoscoImageCard ==
  ASSUME NEW S, IsFiniteSet(S), NEW Op(_)
  PROVE  /\ IsFiniteSet({Op(x) : x \in S})
         /\ Cardinality({Op(x) : x \in S}) <= Cardinality(S)
  <1>1. /\ BoscoFS!IsFiniteSet({Op(x) : x \in S})
        /\ BoscoFS!Cardinality({Op(x) : x \in S}) <= BoscoFS!Cardinality(S)
    BY BoscoFS!FS_Image, BoscoFinBridge, BoscoTL!Isa
  <1>. QED BY <1>1, BoscoCardBridge, BoscoFinBridge, BoscoTL!SMTT("r10")

LEMMA BoscoIntervalCard ==
  ASSUME NEW a \in Nat, NEW b \in Nat, a <= b + 1
  PROVE  IsFiniteSet(a..b) /\ Cardinality(a..b) = b - a + 1
  BY BoscoFS!FS_Interval, BoscoCardBridge, BoscoFinBridge, BoscoTL!SMTT("r10")

(***************************************************************************)
(* Facts about the parameters.                                             *)
(***************************************************************************)
LEMMA BoscoParams ==
  /\ N \in Nat /\ T \in Nat /\ F \in Nat
  /\ moreNplus3Tdiv2 \in Nat /\ moreNminusTdiv2 \in Nat
  /\ N > 3 * T /\ T >= F
  /\ 2 * moreNplus3Tdiv2 >= N + 3 * T + 1
  /\ 2 * moreNminusTdiv2 >= N - T + 1
  BY ParamsInNat, ResilienceCondition, MoreNplus3Tdiv2Def, MoreNminusTdiv2Def, BoscoTL!SMTT("r10")

LEMMA BoscoCorrCard == IsFiniteSet(Corr) /\ Cardinality(Corr) = N - F
  <1>1. 1 \in Nat /\ N - F \in Nat /\ 1 <= (N - F) + 1
    BY BoscoParams, BoscoTL!SMTT("r10")
  <1>2. IsFiniteSet(1 .. (N - F)) /\ Cardinality(1 .. (N - F)) = (N - F) - 1 + 1
    BY <1>1, BoscoIntervalCard, BoscoTL!SMTT("r10")
  <1>. QED BY <1>2, BoscoParams, BoscoTL!SMTT("r10") DEF Corr

LEMMA BoscoFaultyCard == IsFiniteSet(Faulty) /\ Cardinality(Faulty) = F
  <1>1. N - F + 1 \in Nat /\ N \in Nat /\ N - F + 1 <= N + 1
    BY BoscoParams, BoscoTL!SMTT("r10")
  <1>2. IsFiniteSet((N - F + 1) .. N) /\ Cardinality((N - F + 1) .. N) = N - (N - F + 1) + 1
    BY <1>1, BoscoIntervalCard, BoscoTL!SMTT("r10")
  <1>. QED BY <1>2, BoscoParams, BoscoTL!SMTT("r10") DEF Faulty

LEMMA BoscoCorrSubsetCard ==
  ASSUME NEW S, S \subseteq Corr
  PROVE  /\ IsFiniteSet(S)
         /\ Cardinality(S) \in Nat
         /\ Cardinality(S) <= N - F
  BY BoscoCorrCard, BoscoSubsetCard, BoscoCardNat, BoscoTL!SMTT("r10")

(***************************************************************************)
(* The inductive invariant.  BoscoSnd(v) is the set of correct processes  *)
(* that have sent a message of type v.                                     *)
(***************************************************************************)
BoscoSnd(v) == {p \in Corr : <<p, v>> \in sent}

BoscoInv ==
  /\ TypeOK
  /\ sent \subseteq Corr \X M
  /\ \A p \in Corr : pc[p] \in {"V0", "V1"} => \A v \in M : <<p, v>> \notin sent
  /\ BoscoSnd("ECHO0") \cap BoscoSnd("ECHO1") = {}
  /\ \A p \in Corr : pc[p] = "D0" =>
        Cardinality(BoscoSnd("ECHO0")) + F >= moreNplus3Tdiv2
  /\ \A p \in Corr : pc[p] = "D1" =>
        Cardinality(BoscoSnd("ECHO1")) + F >= moreNplus3Tdiv2
  /\ \A p \in Corr : pc[p] = "U0" =>
        Cardinality(BoscoSnd("ECHO0")) + F >= moreNminusTdiv2
  /\ \A p \in Corr : pc[p] = "U1" =>
        Cardinality(BoscoSnd("ECHO1")) + F >= moreNminusTdiv2

LEMMA BoscoSndCard ==
  ASSUME NEW v
  PROVE  /\ IsFiniteSet(BoscoSnd(v))
         /\ Cardinality(BoscoSnd(v)) \in Nat
         /\ Cardinality(BoscoSnd(v)) <= N - F
  <1>1. BoscoSnd(v) \subseteq Corr
    BY BoscoTL!SMTT("r10") DEF BoscoSnd
  <1>. QED BY <1>1, BoscoCorrSubsetCard, BoscoTL!SMTT("r10")

LEMMA BoscoSndMono ==
  ASSUME NEW v, sent \subseteq sent'
  PROVE  Cardinality(BoscoSnd(v)) <= Cardinality(BoscoSnd(v)')
  <1>1. BoscoSnd(v) \subseteq BoscoSnd(v)'
    BY BoscoTL!SMTT("r10") DEF BoscoSnd
  <1>2. BoscoSnd(v)' \subseteq Corr
    BY BoscoTL!SMTT("r10") DEF BoscoSnd
  <1>3. IsFiniteSet(BoscoSnd(v)')
    BY <1>2, BoscoCorrSubsetCard, BoscoTL!SMTT("r10")
  <1>. QED BY <1>1, <1>3, BoscoSubsetCard, BoscoTL!SMTT("r10")

LEMMA BoscoSumBound ==
  ASSUME BoscoSnd("ECHO0") \cap BoscoSnd("ECHO1") = {}
  PROVE  Cardinality(BoscoSnd("ECHO0")) + Cardinality(BoscoSnd("ECHO1")) <= N - F
  <1>1. BoscoSnd("ECHO0") \cup BoscoSnd("ECHO1") \subseteq Corr
    BY BoscoTL!SMTT("r10") DEF BoscoSnd
  <1>2. IsFiniteSet(BoscoSnd("ECHO0")) /\ IsFiniteSet(BoscoSnd("ECHO1"))
    BY BoscoSndCard, BoscoTL!SMTT("r10")
  <1>3. Cardinality(BoscoSnd("ECHO0") \cup BoscoSnd("ECHO1"))
          = Cardinality(BoscoSnd("ECHO0")) + Cardinality(BoscoSnd("ECHO1"))
    BY <1>2, BoscoUnionCard, BoscoTL!SMTT("r10")
  <1>4. Cardinality(BoscoSnd("ECHO0") \cup BoscoSnd("ECHO1")) <= N - F
    BY <1>1, BoscoCorrSubsetCard, BoscoTL!SMTT("r10")
  <1>. QED BY <1>3, <1>4, BoscoTL!SMTT("r10")

(***************************************************************************)
(* Number of v-messages received by a correct process is bounded by the   *)
(* number of correct v-senders plus the number of faulty processes.        *)
(***************************************************************************)
LEMMA BoscoRcvdBound ==
  ASSUME NEW r, NEW v \in M,
         sent \subseteq Corr \X M,
         r \subseteq (sent \cup { <<p, "ECHO0">> : p \in Faulty }
                           \cup { <<p, "ECHO1">> : p \in Faulty })
  PROVE  /\ Cardinality({m \in r : m[2] = v}) \in Nat
         /\ Cardinality({m \in r : m[2] = v}) <= Cardinality(BoscoSnd(v)) + F
  <1> DEFINE Xs == {m \in r : m[2] = v}
  <1> DEFINE Ss == BoscoSnd(v) \cup Faulty
  <1> DEFINE Img == {<<p, v>> : p \in Ss}
  <1>1. Xs \subseteq Img
    <2> SUFFICES ASSUME NEW m \in Xs PROVE m \in Img
      BY BoscoTL!SMTT("r10")
    <2>1. CASE m \in sent
      <3>1. m \in Corr \X M
        BY <2>1, BoscoTL!SMTT("r10")
      <3>2. m = <<m[1], v>> /\ m[1] \in Corr
        BY <3>1, BoscoTL!SMTT("r10")
      <3>3. m[1] \in BoscoSnd(v)
        BY <3>2, <2>1, BoscoTL!SMTT("r10") DEF BoscoSnd
      <3>. QED BY <3>2, <3>3, BoscoTL!SMTT("r10")
    <2>2. CASE m \in { <<p, "ECHO0">> : p \in Faulty }
      BY <2>2, BoscoTL!SMTT("r10")
    <2>3. CASE m \in { <<p, "ECHO1">> : p \in Faulty }
      BY <2>3, BoscoTL!SMTT("r10")
    <2>. QED BY <2>1, <2>2, <2>3, BoscoTL!SMTT("r10")
  <1>2. IsFiniteSet(BoscoSnd(v)) /\ Cardinality(BoscoSnd(v)) \in Nat
    BY BoscoSndCard, BoscoTL!SMTT("r10")
  <1>3. /\ IsFiniteSet(Ss)
        /\ Cardinality(Ss) <= Cardinality(BoscoSnd(v)) + F
    BY <1>2, BoscoFaultyCard, BoscoUnionCard, BoscoTL!SMTT("r10")
  <1>4. IsFiniteSet(Img) /\ Cardinality(Img) <= Cardinality(Ss)
    BY <1>3, BoscoImageCard, BoscoTL!Isa
  <1>5. IsFiniteSet(Xs) /\ Cardinality(Xs) <= Cardinality(Img)
    BY <1>1, <1>4, BoscoSubsetCard, BoscoTL!SMTT("r10")
  <1>6. /\ Cardinality(Xs) \in Nat
        /\ Cardinality(Img) \in Nat
        /\ Cardinality(Ss) \in Nat
    BY <1>3, <1>4, <1>5, BoscoCardNat, BoscoTL!SMTT("r10")
  <1>. QED BY <1>2, <1>3, <1>4, <1>5, <1>6, BoscoParams, BoscoTL!SMTT("r10")

(***************************************************************************)
(* Initiation and consecution of the invariant.                            *)
(***************************************************************************)
LEMMA BoscoInvInit == Init => BoscoInv
  <1> SUFFICES ASSUME Init PROVE BoscoInv
    BY BoscoTL!SMTT("r10")
  <1>1. TypeOK
    BY BoscoTL!SMTT("r10") DEF Init, TypeOK
  <1>2. BoscoSnd("ECHO0") = {} /\ BoscoSnd("ECHO1") = {}
    BY BoscoTL!SMTT("r10") DEF Init, BoscoSnd
  <1>3. \A p \in Corr : pc[p] \in {"V0", "V1"}
    BY BoscoTL!SMTT("r10") DEF Init
  <1>4. sent = {}
    BY BoscoTL!SMTT("r10") DEF Init
  <1>. QED BY <1>1, <1>2, <1>3, <1>4, BoscoTL!SMTT("r10") DEF BoscoInv

LEMMA BoscoIdleStep ==
  ASSUME BoscoInv, sent' = sent, pc' = pc,
         rcvd' \in [Corr -> SUBSET (P \X M)]
  PROVE  BoscoInv'
  BY BoscoTL!Zenon DEF BoscoInv, TypeOK, BoscoSnd

LEMMA BoscoSendStep ==
  ASSUME BoscoInv, NEW self \in Corr, NEW v \in M, NEW X \in {"S0", "S1"},
         pc[self] \in {"V0", "V1"},
         pc' = [pc EXCEPT ![self] = X],
         sent' = sent \cup {<<self, v>>},
         rcvd' \in [Corr -> SUBSET (P \X M)]
  PROVE  BoscoInv'
  <1>1. TypeOK'
    <2>1. self \in P
      BY BoscoParams, BoscoTL!SMTT("r10") DEF Corr, P
    <2>. QED BY <2>1, BoscoTL!SMTT("r10") DEF BoscoInv, TypeOK
  <1>2. (sent \subseteq Corr \X M)'
    BY BoscoTL!SMTT("r10") DEF BoscoInv
  <1>3. (\A p \in Corr : pc[p] \in {"V0", "V1"} => \A w \in M : <<p, w>> \notin sent)'
    BY BoscoTL!SMTT("r10") DEF BoscoInv, TypeOK
  <1>4. (BoscoSnd("ECHO0") \cap BoscoSnd("ECHO1") = {})'
    BY BoscoTL!SMTT("r10") DEF BoscoInv, TypeOK, BoscoSnd, M
  <1>5. sent \subseteq sent'
    BY BoscoTL!SMTT("r10")
  <1>6. /\ Cardinality(BoscoSnd("ECHO0")) <= Cardinality(BoscoSnd("ECHO0")')
        /\ Cardinality(BoscoSnd("ECHO1")) <= Cardinality(BoscoSnd("ECHO1")')
    BY <1>5, BoscoSndMono, BoscoTL!SMTT("r10")
  <1>7. /\ Cardinality(BoscoSnd("ECHO0")) \in Nat
        /\ Cardinality(BoscoSnd("ECHO1")) \in Nat
        /\ Cardinality(BoscoSnd("ECHO0")') \in Nat
        /\ Cardinality(BoscoSnd("ECHO1")') \in Nat
    <2>1. BoscoSnd("ECHO0")' \subseteq Corr /\ BoscoSnd("ECHO1")' \subseteq Corr
      BY BoscoTL!SMTT("r10") DEF BoscoSnd
    <2>. QED BY <2>1, BoscoSndCard, BoscoCorrSubsetCard, BoscoTL!SMTT("r10")
  <1>8. \A p \in Corr : pc'[p] \in {"D0", "D1", "U0", "U1"} => pc'[p] = pc[p]
    BY BoscoTL!SMTT("r10") DEF BoscoInv, TypeOK
  <1>. QED
    BY <1>1, <1>2, <1>3, <1>4, <1>6, <1>7, <1>8, BoscoParams, BoscoTL!SMTT("r10") DEF BoscoInv

LEMMA BoscoQuietStep ==
  ASSUME BoscoInv, NEW self \in Corr,
         NEW X \in {"D0", "D1", "U0", "U1"},
         pc' = [pc EXCEPT ![self] = X],
         sent' = sent,
         rcvd' \in [Corr -> SUBSET (P \X M)],
         X = "D0" => Cardinality(BoscoSnd("ECHO0")) + F >= moreNplus3Tdiv2,
         X = "D1" => Cardinality(BoscoSnd("ECHO1")) + F >= moreNplus3Tdiv2,
         X = "U0" => Cardinality(BoscoSnd("ECHO0")) + F >= moreNminusTdiv2,
         X = "U1" => Cardinality(BoscoSnd("ECHO1")) + F >= moreNminusTdiv2
  PROVE  BoscoInv'
  <1>1. BoscoSnd("ECHO0")' = BoscoSnd("ECHO0") /\ BoscoSnd("ECHO1")' = BoscoSnd("ECHO1")
    BY BoscoTL!SMTT("r10") DEF BoscoSnd
  <1>2. TypeOK'
    BY BoscoTL!SMTT("r10") DEF BoscoInv, TypeOK
  <1>3. (sent \subseteq Corr \X M)'
    BY BoscoTL!SMTT("r10") DEF BoscoInv
  <1>4. (\A p \in Corr : pc[p] \in {"V0", "V1"} => \A w \in M : <<p, w>> \notin sent)'
    BY BoscoTL!SMTT("r10") DEF BoscoInv, TypeOK
  <1>5. (BoscoSnd("ECHO0") \cap BoscoSnd("ECHO1") = {})'
    BY <1>1, BoscoTL!SMTT("r10") DEF BoscoInv
  <1>6. \A p \in Corr : pc'[p] = IF p = self THEN X ELSE pc[p]
    BY BoscoTL!SMTT("r10") DEF BoscoInv, TypeOK
  <1>. QED
    BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, BoscoTL!SMTT("r10") DEF BoscoInv

LEMMA BoscoInvStep == BoscoInv /\ [Next]_vars => BoscoInv'
  <1> SUFFICES ASSUME BoscoInv, [Next]_vars PROVE BoscoInv'
    BY BoscoTL!SMTT("r10")
  <1>1. CASE UNCHANGED vars
    <2>1. pc' = pc /\ rcvd' = rcvd /\ sent' = sent
      BY <1>1, BoscoTL!SMTT("r10") DEF vars
    <2>2. rcvd' \in [Corr -> SUBSET (P \X M)]
      BY <2>1, BoscoTL!SMTT("r10") DEF BoscoInv, TypeOK
    <2>. QED BY <2>1, <2>2, BoscoIdleStep, BoscoTL!SMTT("r10")
  <1>2. CASE Next
    <2>1. PICK self \in Corr : Step(self)
      BY <1>2, BoscoTL!SMTT("r10") DEF Next
    <2>2. PICK r \in SUBSET (P \X M) :
            /\ r \subseteq (sent \cup { <<p, "ECHO0">> : p \in Faulty }
                                 \cup { <<p, "ECHO1">> : p \in Faulty })
            /\ rcvd[self] \subseteq r
            /\ rcvd' = [rcvd EXCEPT ![self] = r]
      BY <2>1, BoscoTL!SMTT("r10") DEF Step, Receive
    <2>3. rcvd' \in [Corr -> SUBSET (P \X M)] /\ rcvd'[self] = r
      BY <2>2, BoscoTL!SMTT("r10") DEF BoscoInv, TypeOK
    <2>4. /\ rcvd0(self) \in Nat
          /\ rcvd0(self) <= Cardinality(BoscoSnd("ECHO0")) + F
      <3>1. /\ Cardinality({m \in r : m[2] = "ECHO0"}) \in Nat
            /\ Cardinality({m \in r : m[2] = "ECHO0"}) <= Cardinality(BoscoSnd("ECHO0")) + F
        BY <2>2, BoscoRcvdBound, BoscoTL!Zenon DEF BoscoInv, M
      <3>. QED BY <2>3, <3>1, BoscoTL!SMTT("r10") DEF rcvd0
    <2>5. /\ rcvd1(self) \in Nat
          /\ rcvd1(self) <= Cardinality(BoscoSnd("ECHO1")) + F
      <3>1. /\ Cardinality({m \in r : m[2] = "ECHO1"}) \in Nat
            /\ Cardinality({m \in r : m[2] = "ECHO1"}) <= Cardinality(BoscoSnd("ECHO1")) + F
        BY <2>2, BoscoRcvdBound, BoscoTL!Zenon DEF BoscoInv, M
      <3>. QED BY <2>3, <3>1, BoscoTL!SMTT("r10") DEF rcvd1
    <2>6. /\ Cardinality(BoscoSnd("ECHO0")) \in Nat
          /\ Cardinality(BoscoSnd("ECHO1")) \in Nat
      BY BoscoSndCard, BoscoTL!SMTT("r10")
    <2>7. CASE UponV0(self)
      BY <2>3, <2>7, BoscoSendStep, BoscoTL!SMTT("r10") DEF UponV0, M
    <2>8. CASE UponV1(self)
      BY <2>3, <2>8, BoscoSendStep, BoscoTL!SMTT("r10") DEF UponV1, M
    <2>9. CASE UponOneStep0(self)
      <3>1. Cardinality(BoscoSnd("ECHO0")) + F >= moreNplus3Tdiv2
        BY <2>4, <2>6, <2>9, BoscoParams, BoscoTL!SMTT("r10") DEF UponOneStep0
      <3>. QED BY <2>3, <2>9, <3>1, BoscoQuietStep, BoscoTL!SMTT("r10") DEF UponOneStep0
    <2>10. CASE UponOneStep1(self)
      <3>1. Cardinality(BoscoSnd("ECHO1")) + F >= moreNplus3Tdiv2
        BY <2>5, <2>6, <2>10, BoscoParams, BoscoTL!SMTT("r10") DEF UponOneStep1
      <3>. QED BY <2>3, <2>10, <3>1, BoscoQuietStep, BoscoTL!SMTT("r10") DEF UponOneStep1
    <2>11. CASE UponUnderlying0(self)
      <3>1. Cardinality(BoscoSnd("ECHO0")) + F >= moreNminusTdiv2
        BY <2>4, <2>6, <2>11, BoscoParams, BoscoTL!SMTT("r10") DEF UponUnderlying0
      <3>. QED BY <2>3, <2>11, <3>1, BoscoQuietStep, BoscoTL!SMTT("r10") DEF UponUnderlying0
    <2>12. CASE UponUnderlying1(self)
      <3>1. Cardinality(BoscoSnd("ECHO1")) + F >= moreNminusTdiv2
        BY <2>5, <2>6, <2>12, BoscoParams, BoscoTL!SMTT("r10") DEF UponUnderlying1
      <3>. QED BY <2>3, <2>12, <3>1, BoscoQuietStep, BoscoTL!SMTT("r10") DEF UponUnderlying1
    <2>13. CASE UponUnderlyingUndecided(self)
      <3>1. /\ Cardinality(BoscoSnd("ECHO0")) + F >= moreNminusTdiv2
            /\ Cardinality(BoscoSnd("ECHO1")) + F >= moreNminusTdiv2
        BY <2>4, <2>5, <2>6, <2>13, BoscoParams, BoscoTL!SMTT("r10") DEF UponUnderlyingUndecided
      <3>2. /\ sent' = sent
            /\ \/ pc' = [pc EXCEPT ![self] = "U0"]
               \/ pc' = [pc EXCEPT ![self] = "U1"]
        BY <2>13, BoscoTL!SMTT("r10") DEF UponUnderlyingUndecided
      <3>. QED BY <2>3, <3>1, <3>2, BoscoQuietStep, BoscoTL!SMTT("r10")
    <2>14. CASE pc' = pc /\ sent' = sent
      BY <2>3, <2>14, BoscoIdleStep, BoscoTL!SMTT("r10")
    <2>. QED
      BY <2>1, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14, BoscoTL!SMTT("r10") DEF Step
  <1>. QED BY <1>1, <1>2, BoscoTL!SMTT("r10")

LEMMA BoscoInvSpec == Spec => []BoscoInv
  BY BoscoInvInit, BoscoInvStep, BoscoTL!PTL DEF Spec

LEMMA BoscoInvSafe == BoscoInv => Lemma3_0 /\ Lemma3_1 /\ Lemma4_0 /\ Lemma4_1
  <1> SUFFICES ASSUME BoscoInv
               PROVE  Lemma3_0 /\ Lemma3_1 /\ Lemma4_0 /\ Lemma4_1
    BY BoscoTL!SMTT("r10")
  <1>1. /\ Cardinality(BoscoSnd("ECHO0")) \in Nat
        /\ Cardinality(BoscoSnd("ECHO1")) \in Nat
        /\ Cardinality(BoscoSnd("ECHO0")) + Cardinality(BoscoSnd("ECHO1")) <= N - F
    BY BoscoSumBound, BoscoSndCard, BoscoTL!SMTT("r10") DEF BoscoInv
  <1>2. ~ /\ Cardinality(BoscoSnd("ECHO0")) + F >= moreNplus3Tdiv2
          /\ Cardinality(BoscoSnd("ECHO1")) + F >= moreNplus3Tdiv2
    BY <1>1, BoscoParams, BoscoTL!SMTT("r10")
  <1>3. ~ /\ Cardinality(BoscoSnd("ECHO0")) + F >= moreNplus3Tdiv2
          /\ Cardinality(BoscoSnd("ECHO1")) + F >= moreNminusTdiv2
    BY <1>1, BoscoParams, BoscoTL!SMTT("r10")
  <1>4. ~ /\ Cardinality(BoscoSnd("ECHO0")) + F >= moreNminusTdiv2
          /\ Cardinality(BoscoSnd("ECHO1")) + F >= moreNplus3Tdiv2
    BY <1>1, BoscoParams, BoscoTL!SMTT("r10")
  <1>. QED
    BY <1>2, <1>3, <1>4, BoscoTL!SMTT("r10") DEF BoscoInv, Lemma3_0, Lemma3_1, Lemma4_0, Lemma4_1
\* END AGENT HELPERS

THEOREM TypeOKCorrect == Spec => []TypeOK
\* BEGIN AGENT PROOF tlaplus_examples_bosco/bosco_TypeOKCorrect.tla
<1>1. BoscoInv => TypeOK
  BY BoscoTL!SMTT("r10") DEF BoscoInv
<1>. QED BY <1>1, BoscoInvSpec, BoscoTL!PTL
\* END AGENT PROOF tlaplus_examples_bosco/bosco_TypeOKCorrect.tla

THEOREM Lemma3_0Correct == Spec => []Lemma3_0
\* BEGIN AGENT PROOF tlaplus_examples_bosco/bosco_Lemma3_0Correct.tla
<1>1. BoscoInv => Lemma3_0
  BY BoscoInvSafe, BoscoTL!SMTT("r10")
<1>. QED BY <1>1, BoscoInvSpec, BoscoTL!PTL
\* END AGENT PROOF tlaplus_examples_bosco/bosco_Lemma3_0Correct.tla

THEOREM Lemma3_1Correct == Spec => []Lemma3_1
\* BEGIN AGENT PROOF tlaplus_examples_bosco/bosco_Lemma3_1Correct.tla
<1>1. BoscoInv => Lemma3_1
  BY BoscoInvSafe, BoscoTL!SMTT("r10")
<1>. QED BY <1>1, BoscoInvSpec, BoscoTL!PTL
\* END AGENT PROOF tlaplus_examples_bosco/bosco_Lemma3_1Correct.tla

THEOREM Lemma4_0Correct == Spec => []Lemma4_0
\* BEGIN AGENT PROOF tlaplus_examples_bosco/bosco_Lemma4_0Correct.tla
<1>1. BoscoInv => Lemma4_0
  BY BoscoInvSafe, BoscoTL!SMTT("r10")
<1>. QED BY <1>1, BoscoInvSpec, BoscoTL!PTL
\* END AGENT PROOF tlaplus_examples_bosco/bosco_Lemma4_0Correct.tla

THEOREM Lemma4_1Correct == Spec => []Lemma4_1
\* BEGIN AGENT PROOF tlaplus_examples_bosco/bosco_Lemma4_1Correct.tla
<1>1. BoscoInv => Lemma4_1
  BY BoscoInvSafe, BoscoTL!SMTT("r10")
<1>. QED BY <1>1, BoscoInvSpec, BoscoTL!PTL
\* END AGENT PROOF tlaplus_examples_bosco/bosco_Lemma4_1Correct.tla
====
