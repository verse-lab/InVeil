---- MODULE SimpleAllocator_proof ----
EXTENDS SimpleAllocator_proofDefs

\* BEGIN AGENT HELPERS
SAAllocTypeOK ==
  /\ unsat \in [Clients -> SUBSET Resources]
  /\ alloc \in [Clients -> SUBSET Resources]

SAMutexInv == SAAllocTypeOK /\ ResourceMutex

LEMMA SAInitImpliesInv == Init => SAMutexInv
BY SMTT("r10") DEF Init, SAMutexInv, SAAllocTypeOK, ResourceMutex

LEMMA SANextPreservesInv == SAMutexInv /\ [Next]_vars => SAMutexInv'
<1> SUFFICES ASSUME SAMutexInv, [Next]_vars PROVE SAMutexInv'
  OBVIOUS
<1>0. /\ unsat \in [Clients -> SUBSET Resources]
      /\ alloc \in [Clients -> SUBSET Resources]
      /\ \A c1, c2 \in Clients : c1 # c2 => alloc[c1] \cap alloc[c2] = {}
  BY SMTT("r10") DEF SAMutexInv, SAAllocTypeOK, ResourceMutex
<1>1. ASSUME NEW c \in Clients, NEW S \in SUBSET Resources, Request(c,S)
      PROVE SAMutexInv'
  <2>1. unsat' = [unsat EXCEPT ![c] = S]
    BY <1>1, SMTT("r10") DEF Request
  <2>2. alloc' = alloc
    BY <1>1, SMTT("r10") DEF Request
  <2>3. unsat' \in [Clients -> SUBSET Resources]
    BY <1>0, <2>1, SMTT("r10")
  <2>. QED
    BY <1>0, <2>2, <2>3, SMTT("r10") DEF SAMutexInv, SAAllocTypeOK, ResourceMutex
<1>2. ASSUME NEW c \in Clients, NEW S \in SUBSET Resources, Allocate(c,S)
      PROVE SAMutexInv'
  <2>1. alloc' = [alloc EXCEPT ![c] = @ \cup S]
    BY <1>2, SMTT("r10") DEF Allocate
  <2>2. unsat' = [unsat EXCEPT ![c] = @ \ S]
    BY <1>2, SMTT("r10") DEF Allocate
  <2>3. \A d \in Clients : S \cap alloc[d] = {}
    <3>1. S \subseteq available
      BY <1>2, SMTT("r10") DEF Allocate
    <3>2. SUFFICES ASSUME NEW d \in Clients, NEW x \in S, x \in alloc[d]
                   PROVE  FALSE
      BY SMTT("r10")
    <3>3. x \in UNION {alloc[d2] : d2 \in Clients}
      BY <3>2, Zenon
    <3>4. x \notin UNION {alloc[d2] : d2 \in Clients}
      BY <3>1, <3>2, Zenon DEF available
    <3>. QED
      BY <3>3, <3>4
  <2>4. \A d \in Clients : alloc'[d] = IF d = c THEN alloc[c] \cup S ELSE alloc[d]
    BY <1>0, <2>1, SMTT("r10")
  <2>5. unsat' \in [Clients -> SUBSET Resources]
    BY <1>0, <2>2, SMTT("r10")
  <2>6. alloc' \in [Clients -> SUBSET Resources]
    BY <1>0, <2>1, SMTT("r10")
  <2>7. \A c1, c2 \in Clients : c1 # c2 => alloc'[c1] \cap alloc'[c2] = {}
    <3> SUFFICES ASSUME NEW c1 \in Clients, NEW c2 \in Clients, c1 # c2
                 PROVE  alloc'[c1] \cap alloc'[c2] = {}
      OBVIOUS
    <3>1. CASE c1 = c
      <4>1. alloc'[c1] = alloc[c] \cup S
        BY <2>4, <3>1, SMTT("r10")
      <4>2. alloc'[c2] = alloc[c2]
        BY <2>4, <3>1, SMTT("r10")
      <4>3. alloc[c] \cap alloc[c2] = {}
        BY <1>0, <3>1, SMTT("r10")
      <4>4. S \cap alloc[c2] = {}
        BY <2>3, SMTT("r10")
      <4>. QED
        BY <4>1, <4>2, <4>3, <4>4, SMTT("r10")
    <3>2. CASE c2 = c
      <4>1. alloc'[c2] = alloc[c] \cup S
        BY <2>4, <3>2, SMTT("r10")
      <4>2. alloc'[c1] = alloc[c1]
        BY <2>4, <3>2, SMTT("r10")
      <4>3. alloc[c1] \cap alloc[c] = {}
        BY <1>0, <3>2, SMTT("r10")
      <4>4. S \cap alloc[c1] = {}
        BY <2>3, SMTT("r10")
      <4>. QED
        BY <4>1, <4>2, <4>3, <4>4, SMTT("r10")
    <3>3. CASE c1 # c /\ c2 # c
      <4>1. alloc'[c1] = alloc[c1] /\ alloc'[c2] = alloc[c2]
        BY <2>4, <3>3, SMTT("r10")
      <4>. QED
        BY <1>0, <4>1, SMTT("r10")
    <3>. QED
      BY <3>1, <3>2, <3>3
  <2>. QED
    BY <2>5, <2>6, <2>7, SMTT("r10") DEF SAMutexInv, SAAllocTypeOK, ResourceMutex
<1>3. ASSUME NEW c \in Clients, NEW S \in SUBSET Resources, Return(c,S)
      PROVE SAMutexInv'
  <2>1. alloc' = [alloc EXCEPT ![c] = @ \ S]
    BY <1>3, SMTT("r10") DEF Return
  <2>2. unsat' = unsat
    BY <1>3, SMTT("r10") DEF Return
  <2>3. \A d \in Clients : alloc'[d] = IF d = c THEN alloc[c] \ S ELSE alloc[d]
    BY <1>0, <2>1, SMTT("r10")
  <2>4. alloc' \in [Clients -> SUBSET Resources]
    BY <1>0, <2>1, SMTT("r10")
  <2>5. \A c1, c2 \in Clients : c1 # c2 => alloc'[c1] \cap alloc'[c2] = {}
    BY <1>0, <2>3, SMTT("r10")
  <2>. QED
    BY <1>0, <2>2, <2>4, <2>5, SMTT("r10") DEF SAMutexInv, SAAllocTypeOK, ResourceMutex
<1>4. CASE UNCHANGED vars
  BY <1>0, <1>4, SMTT("r10") DEF SAMutexInv, SAAllocTypeOK, ResourceMutex, vars
<1>5. QED
  BY <1>1, <1>2, <1>3, <1>4 DEF Next
\* END AGENT HELPERS

THEOREM Mutex == SimpleAllocator => []ResourceMutex
\* BEGIN AGENT PROOF tlaplus_examples_allocator/SimpleAllocator_proof_Mutex.tla
<1>1. Init => SAMutexInv
  BY SAInitImpliesInv
<1>2. SAMutexInv /\ [Next]_vars => SAMutexInv'
  BY SANextPreservesInv
<1>3. SAMutexInv => ResourceMutex
  BY DEF SAMutexInv
<1>4. SimpleAllocator => Init /\ [][Next]_vars
  BY PTL DEF SimpleAllocator
<1>. QED
  BY <1>1, <1>2, <1>3, <1>4, PTL
\* END AGENT PROOF tlaplus_examples_allocator/SimpleAllocator_proof_Mutex.tla
====
