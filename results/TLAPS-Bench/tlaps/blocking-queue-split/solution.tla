---- MODULE BlockingQueueSplit_proofs ----
EXTENDS BlockingQueueSplit_proofsDefs

\* BEGIN AGENT HELPERS
(***************************************************************************)
(* Typing facts: each wait set only ever contains threads of its own kind. *)
(***************************************************************************)
SplitTypeOK == /\ waitSetC \subseteq Consumers
               /\ waitSetP \subseteq Producers

(***************************************************************************)
(* Inductive invariant for deadlock freedom: if every producer waits, the  *)
(* buffer is full; if every consumer waits, the buffer is empty.           *)
(***************************************************************************)
SplitIndInv == /\ SplitTypeOK
               /\ waitSetP = Producers => Len(buffer) = BufCapacity
               /\ waitSetC = Consumers => buffer = <<>>

LEMMA SplitTypeOKInvariant == Spec => []SplitTypeOK
<1>1. Init => SplitTypeOK
  BY SMTT("r30") DEF Init, SplitTypeOK
<1>2. SplitTypeOK /\ [Next]_vars => SplitTypeOK'
  BY SMTT("r30") DEF SplitTypeOK, Next, vars, Put, Get, NotifyOther, Wait
<1>. QED BY <1>1, <1>2, PTL DEF Spec

LEMMA SplitIndInvInvariant == Spec => []SplitIndInv
<1>1. Init => SplitIndInv
  BY Assumption, SMTT("r30") DEF Init, SplitIndInv, SplitTypeOK
<1>2. SplitIndInv /\ [Next]_vars => SplitIndInv'
  <2> SUFFICES ASSUME SplitIndInv, [Next]_vars PROVE SplitIndInv'
    OBVIOUS
  <2>. USE Assumption DEF SplitIndInv, SplitTypeOK
  <2>1. ASSUME NEW p \in Producers, Put(p, p) PROVE SplitIndInv'
    BY <2>1, SMTT("r30") DEF Put, NotifyOther, Wait
  <2>2. ASSUME NEW c \in Consumers, Get(c) PROVE SplitIndInv'
    BY <2>2, SMTT("r30") DEF Get, NotifyOther, Wait
  <2>3. CASE UNCHANGED vars
    BY <2>3, SMTT("r30") DEF vars
  <2>. QED BY <2>1, <2>2, <2>3 DEF Next
<1>. QED BY <1>1, <1>2, PTL DEF Spec
\* END AGENT HELPERS

THEOREM Implements == Spec => A!Spec
\* BEGIN AGENT PROOF tlaplus_examples_BlockingQueue/BlockingQueueSplit_proofs_Implements.tla
<1>1. Init => A!Init
  BY SMTT("r30") DEF Init, A!Init
<1>2. SplitTypeOK /\ [Next]_vars => [A!Next]_A!vars
  <2> SUFFICES ASSUME SplitTypeOK, [Next]_vars PROVE [A!Next]_A!vars
    OBVIOUS
  <2>. USE Assumption DEF SplitTypeOK
  <2>1. ASSUME NEW p \in Producers, Put(p, p) PROVE A!Put(p, p)
    <3>1. p \notin waitSetC \cup waitSetP
      BY <2>1, SMTT("r30") DEF Put
    <3>2. (waitSetC \cup waitSetP) \cap Consumers = waitSetC
      BY SMTT("r30")
    <3>3. CASE /\ Len(buffer) < BufCapacity
               /\ buffer' = Append(buffer, p)
               /\ NotifyOther(waitSetC)
               /\ UNCHANGED waitSetP
      <4>1. A!NotifyOther(Consumers)
        <5>1. CASE waitSetC = {}
          BY <3>2, <3>3, <5>1, SMTT("r30") DEF NotifyOther, A!NotifyOther
        <5>2. CASE waitSetC # {}
          <6>1. PICK x \in waitSetC : waitSetC' = waitSetC \ {x}
            BY <3>3, <5>2 DEF NotifyOther
          <6>2. (waitSetC \cup waitSetP)' = (waitSetC \cup waitSetP) \ {x}
            BY <3>3, <6>1, SMTT("r30")
          <6>. QED BY <3>2, <5>2, <6>1, <6>2, SMTT("r30") DEF A!NotifyOther
        <5>. QED BY <5>1, <5>2
      <4>. QED BY <3>1, <3>3, <4>1 DEF A!Put
    <3>4. CASE /\ Len(buffer) = BufCapacity
               /\ Wait(waitSetP, p)
               /\ UNCHANGED waitSetC
      BY <3>1, <3>4, SMTT("r30") DEF Wait, A!Wait, A!Put
    <3>. QED BY <2>1, <3>3, <3>4 DEF Put
  <2>2. ASSUME NEW c \in Consumers, Get(c) PROVE A!Get(c)
    <3>1. c \notin waitSetC \cup waitSetP
      BY <2>2, SMTT("r30") DEF Get
    <3>2. (waitSetC \cup waitSetP) \cap Producers = waitSetP
      BY SMTT("r30")
    <3>3. CASE /\ buffer # <<>>
               /\ buffer' = Tail(buffer)
               /\ NotifyOther(waitSetP)
               /\ UNCHANGED waitSetC
      <4>1. A!NotifyOther(Producers)
        <5>1. CASE waitSetP = {}
          BY <3>2, <3>3, <5>1, SMTT("r30") DEF NotifyOther, A!NotifyOther
        <5>2. CASE waitSetP # {}
          <6>1. PICK x \in waitSetP : waitSetP' = waitSetP \ {x}
            BY <3>3, <5>2 DEF NotifyOther
          <6>2. (waitSetC \cup waitSetP)' = (waitSetC \cup waitSetP) \ {x}
            BY <3>3, <6>1, SMTT("r30")
          <6>. QED BY <3>2, <5>2, <6>1, <6>2, SMTT("r30") DEF A!NotifyOther
        <5>. QED BY <5>1, <5>2
      <4>. QED BY <3>1, <3>3, <4>1 DEF A!Get
    <3>4. CASE /\ buffer = <<>>
               /\ Wait(waitSetC, c)
               /\ UNCHANGED waitSetP
      BY <3>1, <3>4, SMTT("r30") DEF Wait, A!Wait, A!Get
    <3>. QED BY <2>2, <3>3, <3>4 DEF Get
  <2>3. CASE UNCHANGED vars
    BY <2>3, SMTT("r30") DEF vars, A!vars
  <2>. QED BY <2>1, <2>2, <2>3 DEF Next, A!Next
<1>. QED BY <1>1, <1>2, SplitTypeOKInvariant, PTL DEF Spec, A!Spec
\* END AGENT PROOF tlaplus_examples_BlockingQueue/BlockingQueueSplit_proofs_Implements.tla

THEOREM DeadlockFreedom == Spec => []A!Invariant
\* BEGIN AGENT PROOF tlaplus_examples_BlockingQueue/BlockingQueueSplit_proofs_DeadlockFreedom.tla
<1>1. SplitIndInv => A!Invariant
  <2> SUFFICES ASSUME SplitIndInv,
                      waitSetC \cup waitSetP = Producers \cup Consumers
               PROVE FALSE
    BY DEF A!Invariant
  <2>0. /\ waitSetC \subseteq Consumers
        /\ waitSetP \subseteq Producers
        /\ Producers \cap Consumers = {}
    BY Assumption DEF SplitIndInv, SplitTypeOK
  <2>1. waitSetC = Consumers
    <3>1. ASSUME NEW x \in Consumers PROVE x \in waitSetC
      <4>1. x \in waitSetC \cup waitSetP
        OBVIOUS
      <4>2. x \notin waitSetP
        BY <2>0, SMTT("r30")
      <4>. QED BY <4>1, <4>2
    <3>. QED BY <2>0, <3>1, SMTT("r30")
  <2>2. waitSetP = Producers
    <3>1. ASSUME NEW x \in Producers PROVE x \in waitSetP
      <4>1. x \in waitSetC \cup waitSetP
        OBVIOUS
      <4>2. x \notin waitSetC
        BY <2>0, SMTT("r30")
      <4>. QED BY <4>1, <4>2
    <3>. QED BY <2>0, <3>1, SMTT("r30")
  <2>3. buffer = <<>> /\ Len(buffer) = BufCapacity
    BY <2>1, <2>2 DEF SplitIndInv
  <2>4. Len(<<>>) = 0
    OBVIOUS
  <2>. QED BY <2>3, <2>4, Assumption, SMTT("r30")
<1>. QED BY <1>1, SplitIndInvInvariant, PTL
\* END AGENT PROOF tlaplus_examples_BlockingQueue/BlockingQueueSplit_proofs_DeadlockFreedom.tla
====
