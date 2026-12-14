---- MODULE bcastByz ----
EXTENDS bcastByzDefs

\* BEGIN AGENT HELPERS
(***************************************************************************)
(* Proc = 1..N is finite with exactly N elements.                          *)
(***************************************************************************)
LEMMA BcHlp_ProcCard ==
  IsFiniteSet(Proc) /\ Cardinality(Proc) = N
<1>1. N \in Nat
  BY NTF, SMTT("r10")
<1>2. IsFiniteSet(1..N) /\ Cardinality(1..N) = IF 1 > N THEN 0 ELSE N-1+1
  BY <1>1, FS_Interval, SMTT("r10")
<1> QED
  BY <1>1, <1>2, SMTT("r10") DEF Proc

(***************************************************************************)
(* Finiteness and cardinality facts for a set Cs of processes, its         *)
(* complement Proc \ Cs, and the Byzantine messages (Proc \ Cs) \X M.      *)
(***************************************************************************)
LEMMA BcHlp_Sets ==
  ASSUME NEW Cs \in SUBSET Proc
  PROVE  /\ IsFiniteSet(Cs)
         /\ Cardinality(Cs) \in Nat
         /\ Cardinality(Cs) <= N
         /\ IsFiniteSet(Proc \ Cs)
         /\ Cardinality(Proc \ Cs) = N - Cardinality(Cs)
         /\ IsFiniteSet((Proc \ Cs) \X M)
         /\ Cardinality((Proc \ Cs) \X M) = Cardinality(Proc \ Cs)
<1>1. IsFiniteSet(Proc) /\ Cardinality(Proc) = N
  BY BcHlp_ProcCard, SMTT("r10")
<1>2. IsFiniteSet(Cs) /\ Cardinality(Cs) <= Cardinality(Proc)
  BY <1>1, FS_Subset, SMTT("r10")
<1>3. Cardinality(Cs) \in Nat
  BY <1>2, FS_CardinalityType, SMTT("r10")
<1>4. /\ IsFiniteSet(Proc \ Cs)
      /\ Cardinality(Proc \ Cs) = Cardinality(Proc) - Cardinality(Proc \cap Cs)
  BY <1>1, FS_Difference, SMTT("r10")
<1>5. Proc \cap Cs = Cs
  BY SMTT("r10")
<1>6. Cardinality(Proc \ Cs) \in Nat
  BY <1>4, FS_CardinalityType, SMTT("r10")
<1>7. IsFiniteSet(M) /\ Cardinality(M) = 1
  BY FS_Singleton, SMTT("r10") DEF M
<1>8. /\ IsFiniteSet((Proc \ Cs) \X M)
      /\ Cardinality((Proc \ Cs) \X M) = Cardinality(Proc \ Cs) * Cardinality(M)
  BY <1>4, <1>7, FS_Product, SMTT("r10")
<1> QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, SMTT("r10")

(***************************************************************************)
(* Under IndInv_Unforg_NoBcast no correct process can take a step: every   *)
(* pc is "V0" (so UponV1 and UponAcceptSentBefore are disabled), and since *)
(* sent = {} a process can only have received Byzantine messages, of which *)
(* there are at most T < N - 2*T <= N - T.                                 *)
(***************************************************************************)
LEMMA BcHlp_NoStep ==
  ASSUME IndInv_Unforg_NoBcast, NEW self \in Corr
  PROVE  ~Step(self)
<1> SUFFICES ASSUME Step(self) PROVE FALSE
  BY SMTT("r10")
<1>1. self \in Proc /\ pc[self] = "V0"
  BY SMTT("r10") DEF IndInv_Unforg_NoBcast, FCConstraints
<1>2. PICK newMessages \in SUBSET (sent \cup ByzMsgs) :
        rcvd' = [i \in Proc |-> IF i # self THEN rcvd[i] ELSE rcvd[self] \cup newMessages]
  BY SMTT("r10") DEF Step, ReceiveFromAnySender, Receive
<1>3. rcvd'[self] = rcvd[self] \cup newMessages
  BY <1>1, <1>2, SMTT("r10")
<1>4. rcvd'[self] \subseteq ByzMsgs
  BY <1>1, <1>2, <1>3, SMTT("r10") DEF IndInv_Unforg_NoBcast, TypeOK
<1>5. IsFiniteSet(ByzMsgs) /\ Cardinality(ByzMsgs) <= T
  BY SMTT("r10") DEF IndInv_Unforg_NoBcast, FCConstraints
<1>6. /\ IsFiniteSet(rcvd'[self])
      /\ Cardinality(rcvd'[self]) <= Cardinality(ByzMsgs)
  BY <1>4, <1>5, FS_Subset, SMTT("r10")
<1>7. Cardinality(rcvd'[self]) \in Nat /\ Cardinality(ByzMsgs) \in Nat
  BY <1>5, <1>6, FS_CardinalityType, SMTT("r10")
<1>8. Cardinality(rcvd'[self]) < N - 2*T
  BY <1>5, <1>6, <1>7, NTF, SMTT("r10")
<1> QED
  BY <1>1, <1>7, <1>8, NTF, SMTT("r10")
  DEF Step, UponV1, UponNonFaulty, UponAcceptNotSentBefore, UponAcceptSentBefore

(***************************************************************************)
(* IndInv_Unforg_NoBcast is inductive: only stuttering steps are possible. *)
(***************************************************************************)
LEMMA BcHlp_IndStep ==
  ASSUME IndInv_Unforg_NoBcast, [Next]_vars
  PROVE  IndInv_Unforg_NoBcast'
<1>1. CASE \E self \in Corr : Step(self)
  BY <1>1, BcHlp_NoStep, SMTT("r10")
<1>2. CASE UNCHANGED vars
  <2>1. /\ pc' = pc
        /\ rcvd' = rcvd
        /\ sent' = sent
        /\ Corr' = Corr
        /\ Faulty' = Faulty
    BY <1>2, SMTT("r10") DEF vars
  <2> QED
    BY <2>1, SMTT("r10") DEF IndInv_Unforg_NoBcast, TypeOK, FCConstraints, ByzMsgs
<1> QED
  BY <1>1, <1>2, SMTT("r10") DEF Next
\* END AGENT HELPERS

THEOREM FCConstraints_TypeOK_Init == 
  Init => FCConstraints /\ TypeOK
\* BEGIN AGENT PROOF tlaplus_examples_bcastByz/bcastByz_FCConstraints_TypeOK_Init.tla
<1> SUFFICES ASSUME Init PROVE FCConstraints /\ TypeOK
  BY SMTT("r10")
<1>1. /\ Corr \in SUBSET Proc
      /\ Faulty = Proc \ Corr
      /\ Cardinality(Corr) = N - F
  BY SMTT("r10") DEF Init
<1>2. /\ IsFiniteSet(Corr)
      /\ Cardinality(Corr) \in Nat
      /\ IsFiniteSet(Proc \ Corr)
      /\ Cardinality(Proc \ Corr) = N - Cardinality(Corr)
      /\ IsFiniteSet((Proc \ Corr) \X M)
      /\ Cardinality((Proc \ Corr) \X M) = Cardinality(Proc \ Corr)
  BY <1>1, BcHlp_Sets, SMTT("r10")
<1>3. FCConstraints
  BY <1>1, <1>2, NTF, SMTT("r10") DEF FCConstraints, ByzMsgs
<1>4. TypeOK
  BY <1>1, SMTT("r10") DEF Init, TypeOK, ByzMsgs
<1> QED
  BY <1>3, <1>4, SMTT("r10")
\* END AGENT PROOF tlaplus_examples_bcastByz/bcastByz_FCConstraints_TypeOK_Init.tla

THEOREM FCConstraints_TypeOK_IndInv_Unforg_NoBcast ==  
  IndInv_Unforg_NoBcast => FCConstraints /\ TypeOK
\* BEGIN AGENT PROOF tlaplus_examples_bcastByz/bcastByz_FCConstraints_TypeOK_IndInv_Unforg_NoBcast.tla
BY SMTT("r10") DEF IndInv_Unforg_NoBcast
\* END AGENT PROOF tlaplus_examples_bcastByz/bcastByz_FCConstraints_TypeOK_IndInv_Unforg_NoBcast.tla

THEOREM FCConstraints_TypeOK_IndInv_Unforg_NoBcast_TLC ==  
  IndInv_Unforg_NoBcast_TLC => FCConstraints
\* BEGIN AGENT PROOF tlaplus_examples_bcastByz/bcastByz_FCConstraints_TypeOK_IndInv_Unforg_NoBcast_TLC.tla
<1> SUFFICES ASSUME IndInv_Unforg_NoBcast_TLC PROVE FCConstraints
  BY SMTT("r10")
<1>1. /\ Corr \in SUBSET Proc
      /\ Faulty = Proc \ Corr
      /\ Cardinality(Corr) >= N - T
  BY SMTT("r10") DEF IndInv_Unforg_NoBcast_TLC
<1>2. /\ IsFiniteSet(Corr)
      /\ Cardinality(Corr) \in Nat
      /\ IsFiniteSet(Proc \ Corr)
      /\ Cardinality(Proc \ Corr) = N - Cardinality(Corr)
      /\ IsFiniteSet((Proc \ Corr) \X M)
      /\ Cardinality((Proc \ Corr) \X M) = Cardinality(Proc \ Corr)
  BY <1>1, BcHlp_Sets, SMTT("r10")
<1> QED
  BY <1>1, <1>2, NTF, SMTT("r10") DEF FCConstraints, ByzMsgs
\* END AGENT PROOF tlaplus_examples_bcastByz/bcastByz_FCConstraints_TypeOK_IndInv_Unforg_NoBcast_TLC.tla

THEOREM FCConstraints_TypeOK_SpecNoBcast == SpecNoBcast => [](FCConstraints /\ TypeOK)
\* BEGIN AGENT PROOF tlaplus_examples_bcastByz/bcastByz_FCConstraints_TypeOK_SpecNoBcast.tla
<1>1. InitNoBcast => IndInv_Unforg_NoBcast
  <2> SUFFICES ASSUME InitNoBcast PROVE IndInv_Unforg_NoBcast
    BY SMTT("r10")
  <2>1. FCConstraints /\ TypeOK
    BY FCConstraints_TypeOK_Init, SMTT("r10") DEF InitNoBcast
  <2>2. pc = [i \in Proc |-> "V0"]
    BY SMTT("r10") DEF InitNoBcast
  <2> QED
    BY <2>1, <2>2, SMTT("r10") DEF IndInv_Unforg_NoBcast, InitNoBcast, Init
<1>2. IndInv_Unforg_NoBcast /\ [Next]_vars => IndInv_Unforg_NoBcast'
  BY BcHlp_IndStep, SMTT("r10")
<1>3. IndInv_Unforg_NoBcast => FCConstraints /\ TypeOK
  BY FCConstraints_TypeOK_IndInv_Unforg_NoBcast, SMTT("r10")
<1> QED
  BY <1>1, <1>2, <1>3, PTL DEF SpecNoBcast
\* END AGENT PROOF tlaplus_examples_bcastByz/bcastByz_FCConstraints_TypeOK_SpecNoBcast.tla

THEOREM Unforg_Step4 == SpecNoBcast => []Unforg
\* BEGIN AGENT PROOF tlaplus_examples_bcastByz/bcastByz_Unforg_Step4.tla
<1>1. InitNoBcast => IndInv_Unforg_NoBcast
  <2> SUFFICES ASSUME InitNoBcast PROVE IndInv_Unforg_NoBcast
    BY SMTT("r10")
  <2>1. FCConstraints /\ TypeOK
    BY FCConstraints_TypeOK_Init, SMTT("r10") DEF InitNoBcast
  <2>2. pc = [i \in Proc |-> "V0"]
    BY SMTT("r10") DEF InitNoBcast
  <2> QED
    BY <2>1, <2>2, SMTT("r10") DEF IndInv_Unforg_NoBcast, InitNoBcast, Init
<1>2. IndInv_Unforg_NoBcast /\ [Next]_vars => IndInv_Unforg_NoBcast'
  BY BcHlp_IndStep, SMTT("r10")
<1>3. IndInv_Unforg_NoBcast => Unforg
  BY SMTT("r10") DEF IndInv_Unforg_NoBcast, Unforg
<1> QED
  BY <1>1, <1>2, <1>3, PTL DEF SpecNoBcast
\* END AGENT PROOF tlaplus_examples_bcastByz/bcastByz_Unforg_Step4.tla
====
