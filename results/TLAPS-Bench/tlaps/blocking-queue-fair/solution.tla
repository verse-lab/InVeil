---- MODULE BlockingQueueFair_proofs ----
EXTENDS BlockingQueueFair_proofsDefs

\* BEGIN AGENT HELPERS
BQFInv == /\ waitSeqC \in Seq(Consumers)
          /\ waitSeqP \in Seq(Producers)
          /\ IsInjective(waitSeqC)
          /\ IsInjective(waitSeqP)

LEMMA BQFRangeEmpty == Range(<< >>) = {}
  BY SMTT("r10") DEF Range

LEMMA BQFTailRef ==
  ASSUME NEW S, NEW s \in Seq(S), IsInjective(s), NEW t,
         \/ /\ s = << >>
            /\ t = s
         \/ /\ s # << >>
            /\ t = Tail(s)
  PROVE  /\ t \in Seq(S)
         /\ IsInjective(t)
         /\ \/ /\ Range(s) = {}
               /\ Range(t) = Range(s)
            \/ /\ Range(s) # {}
               /\ \E x \in Range(s) : Range(t) = Range(s) \ {x}
<1>1. CASE s = << >>
  BY <1>1, BQFRangeEmpty, SMTT("r10")
<1>2. CASE s # << >>
  <2>1. /\ Head(s) \in Range(s)
        /\ Tail(s) \in Seq(S)
    BY <1>2, HeadTailProperties, SMTT("r10")
  <2>2. /\ IsInjective(Tail(s))
        /\ Range(Tail(s)) = Range(s) \ {Head(s)}
    BY <1>2, TailInjectiveSeq, SMTT("r10")
  <2>. QED BY <1>2, <2>1, <2>2, SMTT("r10")
<1>. QED BY <1>1, <1>2, SMTT("r10")

LEMMA BQFAppendRef ==
  ASSUME NEW S, NEW s \in Seq(S), IsInjective(s), NEW e \in S, e \notin Range(s)
  PROVE  /\ Append(s, e) \in Seq(S)
         /\ IsInjective(Append(s, e))
         /\ Range(Append(s, e)) = Range(s) \cup {e}
  BY AppendProperties, AppendInjectiveSeq, SMTT("r10")

LEMMA BQFInvInit == Init => BQFInv
  BY EmptySeq, EmptySingletonIsInjective, SMTT("r10") DEF Init, BQFInv

LEMMA BQFInvNext == BQFInv /\ [Next]_vars => BQFInv'
<1> SUFFICES ASSUME BQFInv, [Next]_vars PROVE BQFInv'
  BY SMTT("r10")
<1>1. CASE \E p \in Producers : Put(p, p)
  <2>1. PICK p \in Producers : Put(p, p)
    BY <1>1, SMTT("r10")
  <2>2. CASE /\ Len(buffer) < BufCapacity
             /\ buffer' = Append(buffer, p)
             /\ NotifyOther(waitSeqC)
             /\ UNCHANGED waitSeqP
    BY <2>2, BQFTailRef, SMTT("r10") DEF NotifyOther, BQFInv
  <2>3. CASE /\ Len(buffer) = BufCapacity
             /\ Wait(waitSeqP, p)
             /\ UNCHANGED waitSeqC
    BY <2>1, <2>3, BQFAppendRef, SMTT("r10") DEF Wait, BQFInv, Put
  <2>. QED BY <2>1, <2>2, <2>3, SMTT("r10") DEF Put
<1>2. CASE \E c \in Consumers : Get(c)
  <2>1. PICK c \in Consumers : Get(c)
    BY <1>2, SMTT("r10")
  <2>2. CASE /\ buffer # << >>
             /\ buffer' = Tail(buffer)
             /\ NotifyOther(waitSeqP)
             /\ UNCHANGED waitSeqC
    BY <2>2, BQFTailRef, SMTT("r10") DEF NotifyOther, BQFInv
  <2>3. CASE /\ buffer = << >>
             /\ Wait(waitSeqC, c)
             /\ UNCHANGED waitSeqP
    BY <2>1, <2>3, BQFAppendRef, SMTT("r10") DEF Wait, BQFInv, Get
  <2>. QED BY <2>1, <2>2, <2>3, SMTT("r10") DEF Get
<1>3. CASE UNCHANGED vars
  BY <1>3, SMTT("r10") DEF vars, BQFInv
<1>. QED BY <1>1, <1>2, <1>3, SMTT("r10") DEF Next

LEMMA BQFInvSpec == Spec => []BQFInv
  BY BQFInvInit, BQFInvNext, PTL DEF Spec

LEMMA BQFInitRef == Init => BQS!Init
  BY BQFRangeEmpty, SMTT("r10") DEF Init, BQS!Init

LEMMA BQFNextRef == BQFInv /\ [Next]_vars => [BQS!Next]_BQS!vars
<1> SUFFICES ASSUME BQFInv, [Next]_vars PROVE [BQS!Next]_BQS!vars
  BY SMTT("r10")
<1>1. CASE \E p \in Producers : Put(p, p)
  <2>1. PICK p \in Producers : Put(p, p)
    BY <1>1, SMTT("r10")
  <2>2. CASE /\ Len(buffer) < BufCapacity
             /\ buffer' = Append(buffer, p)
             /\ NotifyOther(waitSeqC)
             /\ UNCHANGED waitSeqP
    <3>1. BQS!NotifyOther(Range(waitSeqC))
      BY <2>2, BQFTailRef, SMTT("r10") DEF NotifyOther, BQFInv, BQS!NotifyOther
    <3>2. BQS!Put(p, p)
      BY <2>1, <2>2, <3>1, SMTT("r10") DEF Put, BQS!Put
    <3>. QED BY <3>2, SMTT("r10") DEF BQS!Next
  <2>3. CASE /\ Len(buffer) = BufCapacity
             /\ Wait(waitSeqP, p)
             /\ UNCHANGED waitSeqC
    <3>1. BQS!Wait(Range(waitSeqP), p)
      BY <2>1, <2>3, BQFAppendRef, SMTT("r10") DEF Wait, BQFInv, Put, BQS!Wait
    <3>2. BQS!Put(p, p)
      BY <2>1, <2>3, <3>1, SMTT("r10") DEF Put, BQS!Put
    <3>. QED BY <3>2, SMTT("r10") DEF BQS!Next
  <2>. QED BY <2>1, <2>2, <2>3, SMTT("r10") DEF Put
<1>2. CASE \E c \in Consumers : Get(c)
  <2>1. PICK c \in Consumers : Get(c)
    BY <1>2, SMTT("r10")
  <2>2. CASE /\ buffer # << >>
             /\ buffer' = Tail(buffer)
             /\ NotifyOther(waitSeqP)
             /\ UNCHANGED waitSeqC
    <3>1. BQS!NotifyOther(Range(waitSeqP))
      BY <2>2, BQFTailRef, SMTT("r10") DEF NotifyOther, BQFInv, BQS!NotifyOther
    <3>2. BQS!Get(c)
      BY <2>1, <2>2, <3>1, SMTT("r10") DEF Get, BQS!Get
    <3>. QED BY <3>2, SMTT("r10") DEF BQS!Next
  <2>3. CASE /\ buffer = << >>
             /\ Wait(waitSeqC, c)
             /\ UNCHANGED waitSeqP
    <3>1. BQS!Wait(Range(waitSeqC), c)
      BY <2>1, <2>3, BQFAppendRef, SMTT("r10") DEF Wait, BQFInv, Get, BQS!Wait
    <3>2. BQS!Get(c)
      BY <2>1, <2>3, <3>1, SMTT("r10") DEF Get, BQS!Get
    <3>. QED BY <3>2, SMTT("r10") DEF BQS!Next
  <2>. QED BY <2>1, <2>2, <2>3, SMTT("r10") DEF Get
<1>3. CASE UNCHANGED vars
  BY <1>3, SMTT("r10") DEF vars, BQS!vars
<1>. QED BY <1>1, <1>2, <1>3, SMTT("r10") DEF Next
\* END AGENT HELPERS

THEOREM Spec => BQS!Spec
\* BEGIN AGENT PROOF tlaplus_examples_BlockingQueue/BlockingQueueFair_proofs_BQS_Spec.tla
BY BQFInitRef, BQFNextRef, BQFInvSpec, PTL DEF Spec, BQS!Spec
\* END AGENT PROOF tlaplus_examples_BlockingQueue/BlockingQueueFair_proofs_BQS_Spec.tla
====
