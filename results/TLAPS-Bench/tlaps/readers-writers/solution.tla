---- MODULE ReadersWriters_proof ----
EXTENDS ReadersWriters_proofDefs

\* BEGIN AGENT HELPERS
LOCAL RWSeqThm == INSTANCE SequenceTheorems

RWPairs == {"read", "write"} \X Actors

RWTypeOK ==
  /\ readers \subseteq Actors
  /\ writers \subseteq Actors
  /\ waiting \in Seq(RWPairs)

RWInv ==
  /\ RWTypeOK
  /\ readers = {} \/ writers = {}
  /\ writers = {} \/ \E a \in Actors : writers = {a}
\* END AGENT HELPERS

THEOREM SafetyCorrect == Spec => []Safety
\* BEGIN AGENT PROOF tlaplus_examples_ReadersWriters/ReadersWriters_proof_SafetyCorrect.tla
<1>1. Init => RWInv
  BY RWSeqThm!EmptySeq, SMTT("r20") DEF Init, RWInv, RWTypeOK
<1>2. RWInv /\ [Next]_vars => RWInv'
  <2> SUFFICES ASSUME RWInv, [Next]_vars PROVE RWInv'
    BY SMTT("r20")
  <2>. USE DEF RWInv, RWTypeOK
  <2>1. ASSUME NEW actor \in Actors, TryRead(actor) PROVE RWInv'
    <3>1. <<"read", actor>> \in RWPairs
      BY SMTT("r20") DEF RWPairs
    <3>. QED BY <2>1, <3>1, RWSeqThm!AppendProperties, SMTT("r20") DEF TryRead
  <2>2. ASSUME NEW actor \in Actors, TryWrite(actor) PROVE RWInv'
    <3>1. <<"write", actor>> \in RWPairs
      BY SMTT("r20") DEF RWPairs
    <3>. QED BY <2>2, <3>1, RWSeqThm!AppendProperties, SMTT("r20") DEF TryWrite
  <2>3. ASSUME ReadOrWrite PROVE RWInv'
    <3>1. waiting # <<>> /\ writers = {}
      BY <2>3, SMTT("r20") DEF ReadOrWrite
    <3>2. /\ Head(waiting) \in RWPairs
          /\ Tail(waiting) \in Seq(RWPairs)
      BY <3>1, RWSeqThm!HeadTailProperties, SMTT("r20")
    <3>3. Head(waiting)[1] \in {"read", "write"} /\ Head(waiting)[2] \in Actors
      BY <3>2, SMTT("r20") DEF RWPairs
    <3>4. CASE Head(waiting)[1] = "read"
      <4>1. Read(Head(waiting)[2])
        BY <2>3, <3>4, SMTT("r20") DEF ReadOrWrite
      <4>. QED BY <4>1, <3>1, <3>2, <3>3, SMTT("r20") DEF Read
    <3>5. CASE Head(waiting)[1] = "write"
      <4>1. Write(Head(waiting)[2])
        BY <2>3, <3>5, SMTT("r20") DEF ReadOrWrite
      <4>. QED BY <4>1, <3>1, <3>2, <3>3, SMTT("r20") DEF Write
    <3>. QED BY <3>3, <3>4, <3>5, SMTT("r20")
  <2>4. ASSUME Stop PROVE RWInv'
    <3>1. PICK actor \in readers \cup writers : StopActivity(actor)
      BY <2>4, SMTT("r20") DEF Stop
    <3>2. CASE actor \in readers
      BY <3>1, <3>2, SMTT("r20") DEF StopActivity
    <3>3. CASE actor \notin readers
      BY <3>1, <3>3, SMTT("r20") DEF StopActivity
    <3>. QED BY <3>2, <3>3, SMTT("r20")
  <2>5. CASE UNCHANGED vars
    BY <2>5, SMTT("r20") DEF vars
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, SMTT("r20") DEF Next
<1>3. RWInv => Safety
  BY FS_EmptySet, FS_Singleton, SMTT("r20") DEF RWInv, Safety
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_ReadersWriters/ReadersWriters_proof_SafetyCorrect.tla
====
