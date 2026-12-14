---- MODULE Allocator ----
EXTENDS AllocatorDefs

\* BEGIN AGENT HELPERS
LOCAL AllocTLAPS == INSTANCE TLAPS
\* END AGENT HELPERS

THEOREM InitTypeInvariant == Init => TypeInvariant
\* BEGIN AGENT PROOF Allocator/Allocator_InitTypeInvariant.tla
PROOF BY AllocTLAPS!SMTT("r10") DEF Init, TypeInvariant
\* END AGENT PROOF Allocator/Allocator_InitTypeInvariant.tla

THEOREM NextTypeInvariant == TypeInvariant /\ Next => TypeInvariant'
\* BEGIN AGENT PROOF Allocator/Allocator_NextTypeInvariant.tla
<1> SUFFICES ASSUME TypeInvariant, Next PROVE TypeInvariant'
  BY AllocTLAPS!SMTT("r10")
<1>1. PICK c \in Client, S \in SUBSET Resource :
             Request(c,S) \/ Allocate(c,S) \/ Return(c,S)
  BY AllocTLAPS!SMTT("r10") DEF Next
<1>2. CASE Request(c,S)
  BY <1>2, AllocTLAPS!SMTT("r10") DEF TypeInvariant, Request
<1>3. CASE Allocate(c,S)
  BY <1>3, AllocTLAPS!SMTT("r10") DEF TypeInvariant, Allocate
<1>4. CASE Return(c,S)
  BY <1>4, AllocTLAPS!SMTT("r10") DEF TypeInvariant, Return
<1> QED
  BY <1>1, <1>2, <1>3, <1>4, AllocTLAPS!SMTT("r10")
\* END AGENT PROOF Allocator/Allocator_NextTypeInvariant.tla

THEOREM InitMutex == Init => Mutex
\* BEGIN AGENT PROOF Allocator/Allocator_InitMutex.tla
PROOF BY AllocTLAPS!SMTT("r10") DEF Init, Mutex
\* END AGENT PROOF Allocator/Allocator_InitMutex.tla

THEOREM NextMutex == TypeInvariant /\ Mutex /\ Next => Mutex'
\* BEGIN AGENT PROOF Allocator/Allocator_NextMutex.tla
<1> SUFFICES ASSUME TypeInvariant, Mutex, Next PROVE Mutex'
  BY AllocTLAPS!SMTT("r10")
<1>1. PICK c \in Client, S \in SUBSET Resource :
             Request(c,S) \/ Allocate(c,S) \/ Return(c,S)
  BY AllocTLAPS!SMTT("r10") DEF Next
<1>2. CASE Request(c,S)
  BY <1>2, AllocTLAPS!SMTT("r10") DEF Mutex, Request
<1>3. CASE Allocate(c,S)
  \* Resources newly granted to c come from `available`, so no client
  \* held them before; every other resource keeps its previous owner.
  <2> SUFFICES ASSUME NEW c1 \in Client, NEW c2 \in Client,
                      NEW r \in Resource,
                      r \in alloc'[c1] \cap alloc'[c2]
               PROVE  c1 = c2
    BY AllocTLAPS!SMTT("r10") DEF Mutex
  <2>1. \A d \in Client :
          alloc'[d] = IF d = c THEN alloc[c] \cup S ELSE alloc[d]
    BY <1>3, AllocTLAPS!SMTT("r10") DEF Allocate, TypeInvariant
  <2>2. CASE r \in S
    <3>1. \A d \in Client : r \notin alloc[d]
      BY <1>3, <2>2, AllocTLAPS!SMTT("r10") DEF Allocate, available
    <3> QED
      BY <2>1, <3>1, AllocTLAPS!SMTT("r10")
  <2>3. CASE r \notin S
    <3>1. r \in alloc[c1] \cap alloc[c2]
      BY <2>1, <2>3, AllocTLAPS!SMTT("r10")
    <3> QED
      BY <3>1, AllocTLAPS!SMTT("r10") DEF Mutex
  <2> QED
    BY <2>2, <2>3, AllocTLAPS!SMTT("r10")
<1>4. CASE Return(c,S)
  \* Returning resources only shrinks allocations.
  <2> SUFFICES ASSUME NEW c1 \in Client, NEW c2 \in Client,
                      NEW r \in Resource,
                      r \in alloc'[c1] \cap alloc'[c2]
               PROVE  c1 = c2
    BY AllocTLAPS!SMTT("r10") DEF Mutex
  <2>1. \A d \in Client : alloc'[d] \subseteq alloc[d]
    BY <1>4, AllocTLAPS!SMTT("r10") DEF Return, TypeInvariant
  <2>2. r \in alloc[c1] \cap alloc[c2]
    BY <2>1, AllocTLAPS!SMTT("r10")
  <2> QED
    BY <2>2, AllocTLAPS!SMTT("r10") DEF Mutex
<1> QED
  BY <1>1, <1>2, <1>3, <1>4, AllocTLAPS!SMTT("r10")
\* END AGENT PROOF Allocator/Allocator_NextMutex.tla
====
