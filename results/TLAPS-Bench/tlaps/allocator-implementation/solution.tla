---- MODULE AllocatorImplementation_proof ----
EXTENDS AllocatorImplementation_proofDefs

\* BEGIN AGENT HELPERS
PSDef(g, ss) ==
  IF ss = {} THEN { << >> }
  ELSE UNION {{Append(sq, x) : sq \in g[ss \ {x}]} : x \in ss}

PSFcn(T) == CHOOSE g : g = [ss \in SUBSET T |-> PSDef(g, ss)]

PSRange(T) == SUBSET Seq(T)

LEMMA PermSeqsIsPSFcn == \A T : Sched!PermSeqs(T) = PSFcn(T)[T]
  BY Zenon DEF Sched!PermSeqs, PSFcn, PSDef

LEMMA PSFcnType ==
  ASSUME NEW T, IsFiniteSet(T)
  PROVE  PSFcn(T) \in [SUBSET T -> SUBSET Seq(T)]
<1>1. FiniteSubsetsOf(T) = SUBSET T
  BY FS_FiniteSubsetsOfFinite, SMTT("r10")
<1>2. IsWellFoundedOn(StrictSubsetOrdering(T), SUBSET T)
  BY <1>1, FS_StrictSubsetOrderingWellFounded, SMTT("r10")
<1>3. WFDefOn(StrictSubsetOrdering(T), SUBSET T, PSDef)
  <2> SUFFICES ASSUME NEW g, NEW h, NEW x \in SUBSET T,
                      \A y \in SetLessThan(x, StrictSubsetOrdering(T), SUBSET T) :
                         g[y] = h[y]
               PROVE  PSDef(g, x) = PSDef(h, x)
    BY SMTT("r10") DEF WFDefOn
  <2>1. \A e \in x : g[x \ {e}] = h[x \ {e}]
    BY SMTT("r10") DEF SetLessThan, StrictSubsetOrdering
  <2>2. \A e \in x : {Append(sq, e) : sq \in g[x \ {e}]}
                      = {Append(sq, e) : sq \in h[x \ {e}]}
    BY <2>1, SMTT("r10")
  <2>3. {{Append(sq, e) : sq \in g[x \ {e}]} : e \in x}
        = {{Append(sq, e) : sq \in h[x \ {e}]} : e \in x}
    BY <2>2, SMTT("r10")
  <2>. QED BY <2>3, SMTT("r10") DEF PSDef
<1>4. OpDefinesFcn(PSFcn(T), SUBSET T, PSDef)
  BY SMTT("r10") DEF OpDefinesFcn, PSFcn
<1>5. WFInductiveDefines(PSFcn(T), SUBSET T, PSDef)
  BY <1>2, <1>3, <1>4, WFInductiveDef, Isa
<1>6. \A g \in [SUBSET T -> PSRange(T)], s \in SUBSET T :
         PSDef(g, s) \in PSRange(T)
  <2> SUFFICES ASSUME NEW g \in [SUBSET T -> SUBSET Seq(T)], NEW s \in SUBSET T
               PROVE  PSDef(g, s) \in SUBSET Seq(T)
    BY SMTT("r10") DEF PSRange
  <2>1. CASE s = {}
    BY <2>1, EmptySeq, SMTT("r10") DEF PSDef
  <2>2. CASE s # {}
    <3>1. \A e \in s : \A sq \in g[s \ {e}] : Append(sq, e) \in Seq(T)
      BY AppendProperties, SMTT("r10")
    <3>. QED BY <2>2, <3>1, SMTT("r10") DEF PSDef
  <2>. QED BY <2>1, <2>2, SMTT("r10")
<1>7. PSRange(T) # {}
  <2>1. {} \in PSRange(T)
    BY SMTT("r10") DEF PSRange
  <2>. QED BY <2>1, SMTT("r10")
<1>8. PSFcn(T) \in [SUBSET T -> PSRange(T)]
  BY ONLY <1>2, <1>3, <1>5, <1>6, <1>7, WFInductiveDefType, Isa
<1>. QED BY <1>8, SMTT("r10") DEF PSRange

LEMMA PermSeqsType ==
  ASSUME NEW T, IsFiniteSet(T)
  PROVE  Sched!PermSeqs(T) \subseteq Seq(T)
BY PSFcnType, PermSeqsIsPSFcn, SMTT("r10")

LEMMA DropType ==
  ASSUME NEW T, NEW s \in Seq(T), NEW i \in 1..Len(s)
  PROVE  Sched!Drop(s, i) \in Seq(T)
<1>1. SubSeq(s, 1, i-1) \in Seq(T)
  BY SubSeqProperties, ElementOfSeq, SMTT("r10")
<1>2. SubSeq(s, i+1, Len(s)) \in Seq(T)
  BY SubSeqProperties, ElementOfSeq, SMTT("r10")
<1>. QED BY <1>1, <1>2, ConcatProperties, SMTT("r10") DEF Sched!Drop
\* END AGENT HELPERS

THEOREM TypeCorrect == Specification => []TypeInvariant
\* BEGIN AGENT PROOF tlaplus_examples_allocator/AllocatorImplementation_proof_TypeCorrect.tla
<1>1. Init => TypeInvariant
  BY SMTT("r10") DEF Init, Sched!Init, TypeInvariant, Sched!TypeInvariant
<1>2. TypeInvariant /\ [Next]_vars => TypeInvariant'
  <2> SUFFICES ASSUME TypeInvariant, [Next]_vars PROVE TypeInvariant'
    BY SMTT("r10")
  <2>. USE DEF TypeInvariant, Sched!TypeInvariant, Messages
  <2>1. ASSUME NEW c \in Clients, NEW S \in SUBSET Resources, Request(c, S)
        PROVE  TypeInvariant'
    BY <2>1, SMTT("r10") DEF Request
  <2>2. ASSUME NEW c \in Clients, NEW S \in SUBSET Resources, Allocate(c, S)
        PROVE  TypeInvariant'
    <3>1. PICK i \in DOMAIN sched :
             sched' = IF S = unsat[c] THEN Sched!Drop(sched, i) ELSE sched
      BY <2>2, SMTT("r10") DEF Allocate, Sched!Allocate
    <3>2. i \in 1..Len(sched)
      BY <3>1, LenProperties, SMTT("r10")
    <3>3. sched' \in Seq(Clients)
      BY <3>1, <3>2, DropType, SMTT("r10")
    <3>. QED BY <2>2, <3>3, SMTT("r10") DEF Allocate, Sched!Allocate
  <2>3. ASSUME NEW c \in Clients, NEW S \in SUBSET Resources, Return(c, S)
        PROVE  TypeInvariant'
    BY <2>3, SMTT("r10") DEF Return
  <2>4. ASSUME NEW m \in network, RReq(m)
        PROVE  TypeInvariant'
    BY <2>4, SMTT("r10") DEF RReq
  <2>5. ASSUME NEW m \in network, RAlloc(m)
        PROVE  TypeInvariant'
    BY <2>5, SMTT("r10") DEF RAlloc
  <2>6. ASSUME NEW m \in network, RRet(m)
        PROVE  TypeInvariant'
    BY <2>6, SMTT("r10") DEF RRet
  <2>7. CASE Schedule
    <3>1. PICK sq \in Sched!PermSeqs(Sched!toSchedule) : sched' = sched \o sq
      BY <2>7, SMTT("r10") DEF Schedule, Sched!Schedule
    <3>2. IsFiniteSet(Sched!toSchedule)
      BY ClientsFinite, FS_Subset, SMTT("r10") DEF Sched!toSchedule
    <3>3. sq \in Seq(Sched!toSchedule)
      BY <3>1, <3>2, PermSeqsType, SMTT("r10")
    <3>4. sq \in Seq(Clients)
      BY <3>3, SeqMonotonic, SMTT("r10") DEF Sched!toSchedule
    <3>5. sched' \in Seq(Clients)
      BY <3>1, <3>4, ConcatProperties, SMTT("r10")
    <3>. QED BY <2>7, <3>5, SMTT("r10") DEF Schedule, Sched!Schedule
  <2>8. CASE UNCHANGED vars
    BY <2>8, SMTT("r10") DEF vars
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, SMTT("r10") DEF Next
<1>. QED BY <1>1, <1>2, PTL DEF Specification
\* END AGENT PROOF tlaplus_examples_allocator/AllocatorImplementation_proof_TypeCorrect.tla
====
