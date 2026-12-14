---- MODULE BlockingQueue_proofs ----
EXTENDS BlockingQueue_proofsDefs

\* BEGIN AGENT HELPERS
AgTypeOK == /\ buffer \in Seq(Producers)
            /\ Len(buffer) \in 0..BufCapacity
            /\ waitSet \subseteq (Producers \cup Consumers)

AgIndInv == /\ AgTypeOK
            /\ Invariant
            /\ buffer = <<>> => \E p \in Producers : p \notin waitSet
            /\ Len(buffer) = BufCapacity => \E c \in Consumers : c \notin waitSet

LEMMA AgInitInv == Init => AgIndInv
BY Assumption, SMTT("r10") DEF Init, AgIndInv, AgTypeOK, Invariant

LEMMA AgNextInv == AgIndInv /\ [Next]_vars => AgIndInv'
<1> SUFFICES ASSUME AgIndInv, [Next]_vars PROVE AgIndInv'
  BY SMTT("r10")
<1> USE Assumption
<1>1. ASSUME NEW p \in Producers, Put(p, p) PROVE AgIndInv'
  <2>1. p \notin waitSet
    BY <1>1, SMTT("r10") DEF Put
  <2>2. CASE Len(buffer) < BufCapacity /\ buffer' = Append(buffer, p) /\ NotifyOther(Consumers)
    BY <2>1, <2>2, SMTT("r20") DEF AgIndInv, AgTypeOK, Invariant, NotifyOther
  <2>3. CASE Len(buffer) = BufCapacity /\ Wait(p)
    BY <2>1, <2>3, SMTT("r20") DEF AgIndInv, AgTypeOK, Invariant, Wait
  <2> QED BY <1>1, <2>2, <2>3, SMTT("r10") DEF Put
<1>2. ASSUME NEW c \in Consumers, Get(c) PROVE AgIndInv'
  <2>1. c \notin waitSet
    BY <1>2, SMTT("r10") DEF Get
  <2>2. CASE buffer # <<>> /\ buffer' = Tail(buffer) /\ NotifyOther(Producers)
    BY <2>1, <2>2, SMTT("r20") DEF AgIndInv, AgTypeOK, Invariant, NotifyOther
  <2>3. CASE buffer = <<>> /\ Wait(c)
    BY <2>1, <2>3, SMTT("r20") DEF AgIndInv, AgTypeOK, Invariant, Wait
  <2> QED BY <1>2, <2>2, <2>3, SMTT("r10") DEF Get
<1>3. CASE UNCHANGED vars
  BY <1>3, SMTT("r10") DEF AgIndInv, AgTypeOK, Invariant, vars
<1> QED BY <1>1, <1>2, <1>3, SMTT("r10") DEF Next
\* END AGENT HELPERS

THEOREM DeadlockFreedom == Spec => []Invariant
\* BEGIN AGENT PROOF tlaplus_examples_BlockingQueue/BlockingQueue_proofs_DeadlockFreedom.tla
<1>1. Init => AgIndInv
  BY AgInitInv, SMTT("r10")
<1>2. AgIndInv /\ [Next]_vars => AgIndInv'
  BY AgNextInv, SMTT("r10")
<1>3. AgIndInv => Invariant
  BY SMTT("r10") DEF AgIndInv
<1> QED BY <1>1, <1>2, <1>3, PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_BlockingQueue/BlockingQueue_proofs_DeadlockFreedom.tla
====
