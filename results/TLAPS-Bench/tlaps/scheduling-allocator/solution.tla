---- MODULE SchedulingAllocator_proof ----
EXTENDS SchedulingAllocator_proofDefs

\* BEGIN AGENT HELPERS
MutexAllocTypeInv == alloc \in [Clients -> SUBSET Resources]

MutexIndInv == MutexAllocTypeInv /\ ResourceMutex

LEMMA MutexInitLemma == Init => MutexIndInv
BY SMTT("r10") DEF Init, MutexIndInv, MutexAllocTypeInv, ResourceMutex

LEMMA MutexNextLemma == MutexIndInv /\ [Next]_vars => MutexIndInv'
<1> SUFFICES ASSUME MutexIndInv, [Next]_vars PROVE MutexIndInv'
  BY Zenon
<1>1. CASE \E c \in Clients, S \in SUBSET Resources :
             Request(c,S) \/ Allocate(c,S) \/ Return(c,S)
  <2>1. PICK c \in Clients, S \in SUBSET Resources :
               Request(c,S) \/ Allocate(c,S) \/ Return(c,S)
    BY <1>1, Zenon
  <2>2. CASE Request(c,S)
    <3>1. alloc' = alloc
      BY <2>2, Zenon DEF Request
    <3>2. QED
      BY <3>1, SMTT("r10") DEF MutexIndInv, MutexAllocTypeInv, ResourceMutex
  <2>3. CASE Allocate(c,S)
    <3>1. S \subseteq available
      BY <2>3, Zenon DEF Allocate
    <3>2. alloc' = [alloc EXCEPT ![c] = @ \cup S]
      BY <2>3, Zenon DEF Allocate
    <3>3. \A d \in Clients : S \cap alloc[d] = {}
      BY <3>1, SMTT("r10") DEF available
    <3>4. MutexAllocTypeInv'
      BY <3>2, SMTT("r10") DEF MutexIndInv, MutexAllocTypeInv
    <3>5. ResourceMutex'
      BY <3>2, <3>3, SMTT("r10") DEF MutexIndInv, MutexAllocTypeInv, ResourceMutex
    <3>6. QED
      BY <3>4, <3>5, Zenon DEF MutexIndInv
  <2>4. CASE Return(c,S)
    <3>1. alloc' = [alloc EXCEPT ![c] = @ \ S]
      BY <2>4, Zenon DEF Return
    <3>2. QED
      BY <3>1, SMTT("r10") DEF MutexIndInv, MutexAllocTypeInv, ResourceMutex
  <2>5. QED
    BY <2>1, <2>2, <2>3, <2>4, Zenon
<1>2. CASE Schedule
  <2>1. alloc' = alloc
    BY <1>2, Zenon DEF Schedule
  <2>2. QED
    BY <2>1, SMTT("r10") DEF MutexIndInv, MutexAllocTypeInv, ResourceMutex
<1>3. CASE UNCHANGED vars
  <2>1. alloc' = alloc
    BY <1>3, Zenon DEF vars
  <2>2. QED
    BY <2>1, SMTT("r10") DEF MutexIndInv, MutexAllocTypeInv, ResourceMutex
<1>4. QED
  BY <1>1, <1>2, <1>3, Zenon DEF Next
\* END AGENT HELPERS

THEOREM Mutex == Allocator => []ResourceMutex
\* BEGIN AGENT PROOF tlaplus_examples_allocator/SchedulingAllocator_proof_Mutex.tla
<1>1. Init => MutexIndInv
  BY MutexInitLemma, Zenon
<1>2. MutexIndInv /\ [Next]_vars => MutexIndInv'
  BY MutexNextLemma, Zenon
<1>3. MutexIndInv => ResourceMutex
  BY Zenon DEF MutexIndInv
<1>4. QED
  BY <1>1, <1>2, <1>3, PTL DEF Allocator
\* END AGENT PROOF tlaplus_examples_allocator/SchedulingAllocator_proof_Mutex.tla
====
