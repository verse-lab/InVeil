---- MODULE WalgitProof ----
EXTENDS WalgitProofDefs

\* BEGIN AGENT HELPERS
LOCAL WTL == INSTANCE TLAPS
LOCAL WNI == INSTANCE NaturalsInduction
LOCAL WFST == INSTANCE FiniteSetTheorems


LEMMA WBridgeFin == \A S : WFST!IsFiniteSet(S) <=> IsFiniteSet(S)
  BY DEF WFST!IsFiniteSet, IsFiniteSet
LEMMA WBridgeCard == \A S : WFST!Cardinality(S) = Cardinality(S)
  BY DEF WFST!Cardinality, Cardinality

LEMMA WFinSingle == ASSUME NEW a1 PROVE IsFiniteSet({a1}) /\ Cardinality({a1}) <= 1
  BY WFST!FS_Singleton, WBridgeFin, WBridgeCard

LEMMA WFinAdd == ASSUME NEW S, NEW x, IsFiniteSet(S)
  PROVE IsFiniteSet(S \cup {x}) /\ Cardinality(S \cup {x}) <= Cardinality(S) + 1 /\ Cardinality(S) \in Nat /\ Cardinality(S \cup {x}) \in Nat
  BY WFST!FS_AddElement, WFST!FS_CardinalityType, WBridgeFin, WBridgeCard

LEMMA WSeqOfFcn == ASSUME NEW S, NEW n \in Nat, NEW f \in [1..n -> S]
  PROVE f \in Seq(S) /\ Len(f) = n
  OBVIOUS

LEMMA WSetToSeqType ==
  ASSUME NEW v \in SUBSET Values, v # {}
  PROVE  SetToSeq(v) \in Seq(Values) /\ Len(SetToSeq(v)) >= 1
<1>1 IsFiniteSet(v)
  BY FiniteDomains, WFST!FS_Subset, WBridgeFin, WBridgeCard
<1>2 Cardinality(v) \in Nat /\ Cardinality(v) # 0
  BY <1>1, WFST!FS_CardinalityType, WFST!FS_EmptySet, WBridgeFin, WBridgeCard
<1>3 \E f \in [1..Cardinality(v) -> v] : IsInjective(f)
  <2>1 WFST!ExistsBijection(1..WFST!Cardinality(v), v)
    BY <1>1, WFST!FS_CardinalityType, WBridgeFin, WBridgeCard
  <2> QED BY <2>1, WBridgeCard DEF WFST!ExistsBijection, WFST!Bijection, WFST!Injection, WFST!IsInjective, IsInjective
<1>4 SetToSeq(v) \in [1..Cardinality(v) -> v]
  BY <1>3 DEF SetToSeq
<1>5 SetToSeq(v) \in [1..Cardinality(v) -> Values]
  BY <1>4
<1> QED BY <1>2, <1>5, WSeqOfFcn

LEMMA WCard13 ==
  ASSUME NEW a1, NEW a2, NEW a3, NEW a4, NEW a5, NEW a6, NEW a7, NEW a8, NEW a9, NEW a10, NEW a11, NEW a12, NEW a13
  PROVE  /\ IsFiniteSet({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13})
         /\ Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13}) <= 13
<1>1 IsFiniteSet({a1}) /\ Cardinality({a1}) <= 1 BY WFinSingle
<1>2 IsFiniteSet({a1, a2}) /\ Cardinality({a1, a2}) <= 2
  <2>1 {a1, a2} = {a1} \cup {a2} OBVIOUS
  <2>2 IsFiniteSet({a1} \cup {a2}) /\ Cardinality({a1} \cup {a2}) <= Cardinality({a1}) + 1 /\ Cardinality({a1}) \in Nat /\ Cardinality({a1} \cup {a2}) \in Nat
    BY <1>1, WFinAdd
  <2>3 Cardinality({a1} \cup {a2}) <= 2
    BY <1>1, <2>2
  <2> QED BY <2>1, <2>2, <2>3, WTL!Zenon
<1>3 IsFiniteSet({a1, a2, a3}) /\ Cardinality({a1, a2, a3}) <= 3
  <2>1 {a1, a2, a3} = {a1, a2} \cup {a3} OBVIOUS
  <2>2 IsFiniteSet({a1, a2} \cup {a3}) /\ Cardinality({a1, a2} \cup {a3}) <= Cardinality({a1, a2}) + 1 /\ Cardinality({a1, a2}) \in Nat /\ Cardinality({a1, a2} \cup {a3}) \in Nat
    BY <1>2, WFinAdd
  <2>3 Cardinality({a1, a2} \cup {a3}) <= 3
    BY <1>2, <2>2
  <2> QED BY <2>1, <2>2, <2>3, WTL!Zenon
<1>4 IsFiniteSet({a1, a2, a3, a4}) /\ Cardinality({a1, a2, a3, a4}) <= 4
  <2>1 {a1, a2, a3, a4} = {a1, a2, a3} \cup {a4} OBVIOUS
  <2>2 IsFiniteSet({a1, a2, a3} \cup {a4}) /\ Cardinality({a1, a2, a3} \cup {a4}) <= Cardinality({a1, a2, a3}) + 1 /\ Cardinality({a1, a2, a3}) \in Nat /\ Cardinality({a1, a2, a3} \cup {a4}) \in Nat
    BY <1>3, WFinAdd
  <2>3 Cardinality({a1, a2, a3} \cup {a4}) <= 4
    BY <1>3, <2>2
  <2> QED BY <2>1, <2>2, <2>3, WTL!Zenon
<1>5 IsFiniteSet({a1, a2, a3, a4, a5}) /\ Cardinality({a1, a2, a3, a4, a5}) <= 5
  <2>1 {a1, a2, a3, a4, a5} = {a1, a2, a3, a4} \cup {a5} OBVIOUS
  <2>2 IsFiniteSet({a1, a2, a3, a4} \cup {a5}) /\ Cardinality({a1, a2, a3, a4} \cup {a5}) <= Cardinality({a1, a2, a3, a4}) + 1 /\ Cardinality({a1, a2, a3, a4}) \in Nat /\ Cardinality({a1, a2, a3, a4} \cup {a5}) \in Nat
    BY <1>4, WFinAdd
  <2>3 Cardinality({a1, a2, a3, a4} \cup {a5}) <= 5
    BY <1>4, <2>2
  <2> QED BY <2>1, <2>2, <2>3, WTL!Zenon
<1>6 IsFiniteSet({a1, a2, a3, a4, a5, a6}) /\ Cardinality({a1, a2, a3, a4, a5, a6}) <= 6
  <2>1 {a1, a2, a3, a4, a5, a6} = {a1, a2, a3, a4, a5} \cup {a6} OBVIOUS
  <2>2 IsFiniteSet({a1, a2, a3, a4, a5} \cup {a6}) /\ Cardinality({a1, a2, a3, a4, a5} \cup {a6}) <= Cardinality({a1, a2, a3, a4, a5}) + 1 /\ Cardinality({a1, a2, a3, a4, a5}) \in Nat /\ Cardinality({a1, a2, a3, a4, a5} \cup {a6}) \in Nat
    BY <1>5, WFinAdd
  <2>3 Cardinality({a1, a2, a3, a4, a5} \cup {a6}) <= 6
    BY <1>5, <2>2
  <2> QED BY <2>1, <2>2, <2>3, WTL!Zenon
<1>7 IsFiniteSet({a1, a2, a3, a4, a5, a6, a7}) /\ Cardinality({a1, a2, a3, a4, a5, a6, a7}) <= 7
  <2>1 {a1, a2, a3, a4, a5, a6, a7} = {a1, a2, a3, a4, a5, a6} \cup {a7} OBVIOUS
  <2>2 IsFiniteSet({a1, a2, a3, a4, a5, a6} \cup {a7}) /\ Cardinality({a1, a2, a3, a4, a5, a6} \cup {a7}) <= Cardinality({a1, a2, a3, a4, a5, a6}) + 1 /\ Cardinality({a1, a2, a3, a4, a5, a6}) \in Nat /\ Cardinality({a1, a2, a3, a4, a5, a6} \cup {a7}) \in Nat
    BY <1>6, WFinAdd
  <2>3 Cardinality({a1, a2, a3, a4, a5, a6} \cup {a7}) <= 7
    BY <1>6, <2>2
  <2> QED BY <2>1, <2>2, <2>3, WTL!Zenon
<1>8 IsFiniteSet({a1, a2, a3, a4, a5, a6, a7, a8}) /\ Cardinality({a1, a2, a3, a4, a5, a6, a7, a8}) <= 8
  <2>1 {a1, a2, a3, a4, a5, a6, a7, a8} = {a1, a2, a3, a4, a5, a6, a7} \cup {a8} OBVIOUS
  <2>2 IsFiniteSet({a1, a2, a3, a4, a5, a6, a7} \cup {a8}) /\ Cardinality({a1, a2, a3, a4, a5, a6, a7} \cup {a8}) <= Cardinality({a1, a2, a3, a4, a5, a6, a7}) + 1 /\ Cardinality({a1, a2, a3, a4, a5, a6, a7}) \in Nat /\ Cardinality({a1, a2, a3, a4, a5, a6, a7} \cup {a8}) \in Nat
    BY <1>7, WFinAdd
  <2>3 Cardinality({a1, a2, a3, a4, a5, a6, a7} \cup {a8}) <= 8
    BY <1>7, <2>2
  <2> QED BY <2>1, <2>2, <2>3, WTL!Zenon
<1>9 IsFiniteSet({a1, a2, a3, a4, a5, a6, a7, a8, a9}) /\ Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9}) <= 9
  <2>1 {a1, a2, a3, a4, a5, a6, a7, a8, a9} = {a1, a2, a3, a4, a5, a6, a7, a8} \cup {a9} OBVIOUS
  <2>2 IsFiniteSet({a1, a2, a3, a4, a5, a6, a7, a8} \cup {a9}) /\ Cardinality({a1, a2, a3, a4, a5, a6, a7, a8} \cup {a9}) <= Cardinality({a1, a2, a3, a4, a5, a6, a7, a8}) + 1 /\ Cardinality({a1, a2, a3, a4, a5, a6, a7, a8}) \in Nat /\ Cardinality({a1, a2, a3, a4, a5, a6, a7, a8} \cup {a9}) \in Nat
    BY <1>8, WFinAdd
  <2>3 Cardinality({a1, a2, a3, a4, a5, a6, a7, a8} \cup {a9}) <= 9
    BY <1>8, <2>2
  <2> QED BY <2>1, <2>2, <2>3, WTL!Zenon
<1>10 IsFiniteSet({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10}) /\ Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10}) <= 10
  <2>1 {a1, a2, a3, a4, a5, a6, a7, a8, a9, a10} = {a1, a2, a3, a4, a5, a6, a7, a8, a9} \cup {a10} OBVIOUS
  <2>2 IsFiniteSet({a1, a2, a3, a4, a5, a6, a7, a8, a9} \cup {a10}) /\ Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9} \cup {a10}) <= Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9}) + 1 /\ Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9}) \in Nat /\ Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9} \cup {a10}) \in Nat
    BY <1>9, WFinAdd
  <2>3 Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9} \cup {a10}) <= 10
    BY <1>9, <2>2
  <2> QED BY <2>1, <2>2, <2>3, WTL!Zenon
<1>11 IsFiniteSet({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11}) /\ Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11}) <= 11
  <2>1 {a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11} = {a1, a2, a3, a4, a5, a6, a7, a8, a9, a10} \cup {a11} OBVIOUS
  <2>2 IsFiniteSet({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10} \cup {a11}) /\ Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10} \cup {a11}) <= Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10}) + 1 /\ Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10}) \in Nat /\ Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10} \cup {a11}) \in Nat
    BY <1>10, WFinAdd
  <2>3 Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10} \cup {a11}) <= 11
    BY <1>10, <2>2
  <2> QED BY <2>1, <2>2, <2>3, WTL!Zenon
<1>12 IsFiniteSet({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12}) /\ Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12}) <= 12
  <2>1 {a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12} = {a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11} \cup {a12} OBVIOUS
  <2>2 IsFiniteSet({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11} \cup {a12}) /\ Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11} \cup {a12}) <= Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11}) + 1 /\ Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11}) \in Nat /\ Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11} \cup {a12}) \in Nat
    BY <1>11, WFinAdd
  <2>3 Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11} \cup {a12}) <= 12
    BY <1>11, <2>2
  <2> QED BY <2>1, <2>2, <2>3, WTL!Zenon
<1>13 IsFiniteSet({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13}) /\ Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13}) <= 13
  <2>1 {a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13} = {a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12} \cup {a13} OBVIOUS
  <2>2 IsFiniteSet({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12} \cup {a13}) /\ Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12} \cup {a13}) <= Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12}) + 1 /\ Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12}) \in Nat /\ Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12} \cup {a13}) \in Nat
    BY <1>12, WFinAdd
  <2>3 Cardinality({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12} \cup {a13}) <= 13
    BY <1>12, <2>2
  <2> QED BY <2>1, <2>2, <2>3, WTL!Zenon
<1> QED BY <1>13

LEMMA WLabelsDistinct ==
  /\ IDLE # GET_MANIFEST /\ IDLE # REPLAY_WAL /\ IDLE # CLAIM_SLOT
  /\ IDLE # CAS_MANIFEST /\ IDLE # CHECK_SLOT /\ IDLE # DELETE_OWN_SEGMENT
  /\ IDLE # DELETE_BURNED_SEGMENTS /\ IDLE # READY /\ IDLE # COMMIT_CHECKPOINT
  /\ IDLE # ILLEGAL_STATE /\ IDLE # REPLICATE /\ IDLE # WRITE
  /\ IDLE # CHECKPOINT /\ GET_MANIFEST # REPLAY_WAL /\ GET_MANIFEST # CLAIM_SLOT
  /\ GET_MANIFEST # CAS_MANIFEST /\ GET_MANIFEST # CHECK_SLOT /\ GET_MANIFEST # DELETE_OWN_SEGMENT
  /\ GET_MANIFEST # DELETE_BURNED_SEGMENTS /\ GET_MANIFEST # READY /\ GET_MANIFEST # COMMIT_CHECKPOINT
  /\ GET_MANIFEST # ILLEGAL_STATE /\ GET_MANIFEST # REPLICATE /\ GET_MANIFEST # WRITE
  /\ GET_MANIFEST # CHECKPOINT /\ REPLAY_WAL # CLAIM_SLOT /\ REPLAY_WAL # CAS_MANIFEST
  /\ REPLAY_WAL # CHECK_SLOT /\ REPLAY_WAL # DELETE_OWN_SEGMENT /\ REPLAY_WAL # DELETE_BURNED_SEGMENTS
  /\ REPLAY_WAL # READY /\ REPLAY_WAL # COMMIT_CHECKPOINT /\ REPLAY_WAL # ILLEGAL_STATE
  /\ REPLAY_WAL # REPLICATE /\ REPLAY_WAL # WRITE /\ REPLAY_WAL # CHECKPOINT
  /\ CLAIM_SLOT # CAS_MANIFEST /\ CLAIM_SLOT # CHECK_SLOT /\ CLAIM_SLOT # DELETE_OWN_SEGMENT
  /\ CLAIM_SLOT # DELETE_BURNED_SEGMENTS /\ CLAIM_SLOT # READY /\ CLAIM_SLOT # COMMIT_CHECKPOINT
  /\ CLAIM_SLOT # ILLEGAL_STATE /\ CLAIM_SLOT # REPLICATE /\ CLAIM_SLOT # WRITE
  /\ CLAIM_SLOT # CHECKPOINT /\ CAS_MANIFEST # CHECK_SLOT /\ CAS_MANIFEST # DELETE_OWN_SEGMENT
  /\ CAS_MANIFEST # DELETE_BURNED_SEGMENTS /\ CAS_MANIFEST # READY /\ CAS_MANIFEST # COMMIT_CHECKPOINT
  /\ CAS_MANIFEST # ILLEGAL_STATE /\ CAS_MANIFEST # REPLICATE /\ CAS_MANIFEST # WRITE
  /\ CAS_MANIFEST # CHECKPOINT /\ CHECK_SLOT # DELETE_OWN_SEGMENT /\ CHECK_SLOT # DELETE_BURNED_SEGMENTS
  /\ CHECK_SLOT # READY /\ CHECK_SLOT # COMMIT_CHECKPOINT /\ CHECK_SLOT # ILLEGAL_STATE
  /\ CHECK_SLOT # REPLICATE /\ CHECK_SLOT # WRITE /\ CHECK_SLOT # CHECKPOINT
  /\ DELETE_OWN_SEGMENT # DELETE_BURNED_SEGMENTS /\ DELETE_OWN_SEGMENT # READY /\ DELETE_OWN_SEGMENT # COMMIT_CHECKPOINT
  /\ DELETE_OWN_SEGMENT # ILLEGAL_STATE /\ DELETE_OWN_SEGMENT # REPLICATE /\ DELETE_OWN_SEGMENT # WRITE
  /\ DELETE_OWN_SEGMENT # CHECKPOINT /\ DELETE_BURNED_SEGMENTS # READY /\ DELETE_BURNED_SEGMENTS # COMMIT_CHECKPOINT
  /\ DELETE_BURNED_SEGMENTS # ILLEGAL_STATE /\ DELETE_BURNED_SEGMENTS # REPLICATE /\ DELETE_BURNED_SEGMENTS # WRITE
  /\ DELETE_BURNED_SEGMENTS # CHECKPOINT /\ READY # COMMIT_CHECKPOINT /\ READY # ILLEGAL_STATE
  /\ READY # REPLICATE /\ READY # WRITE /\ READY # CHECKPOINT
  /\ COMMIT_CHECKPOINT # ILLEGAL_STATE /\ COMMIT_CHECKPOINT # REPLICATE /\ COMMIT_CHECKPOINT # WRITE
  /\ COMMIT_CHECKPOINT # CHECKPOINT /\ ILLEGAL_STATE # REPLICATE /\ ILLEGAL_STATE # WRITE
  /\ ILLEGAL_STATE # CHECKPOINT /\ REPLICATE # WRITE /\ REPLICATE # CHECKPOINT
  /\ WRITE # CHECKPOINT
<1>1 IDLE \notin {GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT}
  <2> SUFFICES ASSUME IDLE \in {GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} PROVE FALSE OBVIOUS
  <2>1 {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} = {GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} OBVIOUS
  <2>2 Cardinality({GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT}) <= 13 BY WCard13
  <2> QED BY <2>1, <2>2, DistinctLabels
<1>2 GET_MANIFEST \notin {IDLE, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT}
  <2> SUFFICES ASSUME GET_MANIFEST \in {IDLE, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} PROVE FALSE OBVIOUS
  <2>1 {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} = {IDLE, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} OBVIOUS
  <2>2 Cardinality({IDLE, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT}) <= 13 BY WCard13
  <2> QED BY <2>1, <2>2, DistinctLabels
<1>3 REPLAY_WAL \notin {IDLE, GET_MANIFEST, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT}
  <2> SUFFICES ASSUME REPLAY_WAL \in {IDLE, GET_MANIFEST, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} PROVE FALSE OBVIOUS
  <2>1 {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} = {IDLE, GET_MANIFEST, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} OBVIOUS
  <2>2 Cardinality({IDLE, GET_MANIFEST, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT}) <= 13 BY WCard13
  <2> QED BY <2>1, <2>2, DistinctLabels
<1>4 CLAIM_SLOT \notin {IDLE, GET_MANIFEST, REPLAY_WAL, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT}
  <2> SUFFICES ASSUME CLAIM_SLOT \in {IDLE, GET_MANIFEST, REPLAY_WAL, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} PROVE FALSE OBVIOUS
  <2>1 {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} = {IDLE, GET_MANIFEST, REPLAY_WAL, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} OBVIOUS
  <2>2 Cardinality({IDLE, GET_MANIFEST, REPLAY_WAL, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT}) <= 13 BY WCard13
  <2> QED BY <2>1, <2>2, DistinctLabels
<1>5 CAS_MANIFEST \notin {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT}
  <2> SUFFICES ASSUME CAS_MANIFEST \in {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} PROVE FALSE OBVIOUS
  <2>1 {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} = {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} OBVIOUS
  <2>2 Cardinality({IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT}) <= 13 BY WCard13
  <2> QED BY <2>1, <2>2, DistinctLabels
<1>6 CHECK_SLOT \notin {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT}
  <2> SUFFICES ASSUME CHECK_SLOT \in {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} PROVE FALSE OBVIOUS
  <2>1 {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} = {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} OBVIOUS
  <2>2 Cardinality({IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT}) <= 13 BY WCard13
  <2> QED BY <2>1, <2>2, DistinctLabels
<1>7 DELETE_OWN_SEGMENT \notin {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT}
  <2> SUFFICES ASSUME DELETE_OWN_SEGMENT \in {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} PROVE FALSE OBVIOUS
  <2>1 {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} = {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} OBVIOUS
  <2>2 Cardinality({IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT}) <= 13 BY WCard13
  <2> QED BY <2>1, <2>2, DistinctLabels
<1>8 DELETE_BURNED_SEGMENTS \notin {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT}
  <2> SUFFICES ASSUME DELETE_BURNED_SEGMENTS \in {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} PROVE FALSE OBVIOUS
  <2>1 {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} = {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} OBVIOUS
  <2>2 Cardinality({IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT}) <= 13 BY WCard13
  <2> QED BY <2>1, <2>2, DistinctLabels
<1>9 READY \notin {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT}
  <2> SUFFICES ASSUME READY \in {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} PROVE FALSE OBVIOUS
  <2>1 {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} = {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} OBVIOUS
  <2>2 Cardinality({IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT}) <= 13 BY WCard13
  <2> QED BY <2>1, <2>2, DistinctLabels
<1>10 COMMIT_CHECKPOINT \notin {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT}
  <2> SUFFICES ASSUME COMMIT_CHECKPOINT \in {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} PROVE FALSE OBVIOUS
  <2>1 {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} = {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} OBVIOUS
  <2>2 Cardinality({IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT}) <= 13 BY WCard13
  <2> QED BY <2>1, <2>2, DistinctLabels
<1>11 ILLEGAL_STATE \notin {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, REPLICATE, WRITE, CHECKPOINT}
  <2> SUFFICES ASSUME ILLEGAL_STATE \in {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, REPLICATE, WRITE, CHECKPOINT} PROVE FALSE OBVIOUS
  <2>1 {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} = {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, REPLICATE, WRITE, CHECKPOINT} OBVIOUS
  <2>2 Cardinality({IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, REPLICATE, WRITE, CHECKPOINT}) <= 13 BY WCard13
  <2> QED BY <2>1, <2>2, DistinctLabels
<1>12 REPLICATE \notin {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, WRITE, CHECKPOINT}
  <2> SUFFICES ASSUME REPLICATE \in {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, WRITE, CHECKPOINT} PROVE FALSE OBVIOUS
  <2>1 {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} = {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, WRITE, CHECKPOINT} OBVIOUS
  <2>2 Cardinality({IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, WRITE, CHECKPOINT}) <= 13 BY WCard13
  <2> QED BY <2>1, <2>2, DistinctLabels
<1>13 WRITE \notin {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, CHECKPOINT}
  <2> SUFFICES ASSUME WRITE \in {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, CHECKPOINT} PROVE FALSE OBVIOUS
  <2>1 {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} = {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, CHECKPOINT} OBVIOUS
  <2>2 Cardinality({IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, CHECKPOINT}) <= 13 BY WCard13
  <2> QED BY <2>1, <2>2, DistinctLabels
<1>14 CHECKPOINT \notin {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE}
  <2> SUFFICES ASSUME CHECKPOINT \in {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE} PROVE FALSE OBVIOUS
  <2>1 {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE, CHECKPOINT} = {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE} OBVIOUS
  <2>2 Cardinality({IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT, ILLEGAL_STATE, REPLICATE, WRITE}) <= 13 BY WCard13
  <2> QED BY <2>1, <2>2, DistinctLabels
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14

(***************************************************************************)
(* Inductive invariant.                                                    *)
(***************************************************************************)
WCP(M) == IF M.checkpoint = None THEN 0 ELSE M.checkpoint.seq
WPre(ac, x) == [i \in {j \in DOMAIN ac : j <= x} |-> ac[i]]
WSegE(ac, f, l) == [i \in f..l |-> ac[i]]
WPendSt == {CAS_MANIFEST, DELETE_OWN_SEGMENT}
WWSt == {CLAIM_SLOT, CHECK_SLOT, CAS_MANIFEST}
WAllSt == {IDLE, REPLAY_WAL, CLAIM_SLOT, CAS_MANIFEST, CHECK_SLOT,
           DELETE_OWN_SEGMENT, DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT}
WPKey(q) == rPendingSegment[q].segment.attemptKey
WPRef(q) == rPendingSegment[q].ref

\* A committed segment reference: the store-dependent facts.
WCSeg(sr) ==
  /\ sr.id \in DOMAIN logSegments
  /\ sr.id \in DOMAIN auxCommitted
  /\ sr.firstSeq..sr.lastSeq \subseteq DOMAIN auxCommitted
  /\ logSegments[sr.id].entries = WSegE(auxCommitted, sr.firstSeq, sr.lastSeq)
  /\ \A q \in Replicas : rState[q] \in WPendSt =>
                           logSegments[sr.id].attemptKey # WPKey(q)

\* A committed checkpoint reference.
WCPOK(c) ==
  /\ c \in CheckpointRefType
  /\ c.id \in DOMAIN checkpoints
  /\ checkpoints[c.id].seq = c.seq
  /\ checkpoints[c.id].entries = WPre(auxCommitted, c.seq)
  /\ c.seq \in DOMAIN auxCommitted

\* State-independent well-formedness of a manifest.
WMStruct(M) ==
  /\ M \in ManifestType
  /\ WCP(M) <= M.headSeq
  /\ \A sr \in M.logSegments :
        /\ sr.id = sr.firstSeq
        /\ 1 <= sr.firstSeq
        /\ sr.firstSeq <= sr.lastSeq
        /\ sr.lastSeq <= M.headSeq
        /\ WCP(M) < sr.firstSeq
  /\ \A s1, s2 \in M.logSegments :
        s1 # s2 /\ s1.firstSeq <= s2.firstSeq => s1.lastSeq < s2.firstSeq

\* Store-dependent facts about a manifest.
WMStore(M) ==
  /\ M.headSeq = 0 \/ M.headSeq \in DOMAIN auxCommitted
  /\ M.checkpoint # None => WCPOK(M.checkpoint)
  /\ \A sr \in M.logSegments : WCSeg(sr)
  /\ \A j \in DOMAIN auxCommitted :
        WCP(M) < j /\ j <= M.headSeq =>
           \E sr \in M.logSegments : sr.firstSeq <= j /\ j <= sr.lastSeq

\* Relation of a (possibly stale) manifest to the current one.
WMRel(M) ==
  /\ M.headSeq <= manifest.headSeq
  /\ M.version <= manifest.version
  /\ M.version = manifest.version => M = manifest
  /\ WCP(M) <= WCP(manifest)
  /\ \A sr \in M.logSegments : sr \in manifest.logSegments \/ sr.lastSeq <= WCP(manifest)

WMOK(M) == WMStruct(M) /\ WMStore(M) /\ WMRel(M)

WBnd(M, a) == a <= WCP(M) \/ \E sr \in M.logSegments : sr.lastSeq = a

WPendOK(q) ==
  /\ WPRef(q) \in LogSegmentRefType
  /\ WPRef(q).id = WPRef(q).firstSeq
  /\ WPRef(q).firstSeq <= WPRef(q).lastSeq
  /\ rPendingSegment[q].segment.entries \in [WPRef(q).firstSeq..WPRef(q).lastSeq -> Values]
  /\ WPKey(q) \in Nat
  /\ WPKey(q) < auxAttemptKey
  /\ rAppliedSeq[q] < WPRef(q).firstSeq

WPresent(q) ==
  /\ WPRef(q).id \in DOMAIN logSegments
  /\ logSegments[WPRef(q).id] = rPendingSegment[q].segment

WBurnOK(q) ==
  \A i \in 1..Len(rBurned[q]) :
     rAppliedSeq[q] < rBurned[q][i].id /\ rBurned[q][i].id < rCandidateSeq[q]

WBurnDel(q) ==
  \A i \in 1..Len(rBurned[q]) :
     rBurned[q][i].id \notin DOMAIN auxCommitted /\ rBurned[q][i].id < manifest.headSeq

WRInv(q) ==
  /\ rState[q] \in WAllSt
  /\ rAppliedSeq[q] <= manifest.headSeq
  /\ rMachineData[q] = WPre(auxCommitted, rAppliedSeq[q])
  /\ WBnd(manifest, rAppliedSeq[q])
  /\ rState[q] # IDLE =>
        /\ WMOK(rManifest[q])
        /\ WBnd(rManifest[q], rAppliedSeq[q])
        /\ rAppliedSeq[q] <= rManifest[q].headSeq
  /\ rState[q] \in {READY, CLAIM_SLOT, CHECK_SLOT, CAS_MANIFEST,
                    DELETE_BURNED_SEGMENTS, COMMIT_CHECKPOINT} =>
        rAppliedSeq[q] = rManifest[q].headSeq
  /\ rState[q] = READY => rOperation[q] = READY
  /\ rState[q] = REPLAY_WAL => rOperation[q] \in {REPLICATE, WRITE}
  /\ rState[q] = REPLAY_WAL /\ rOperation[q] = WRITE =>
        rCandidateSeq[q] = rManifest[q].headSeq + 1
  /\ (\/ rState[q] \in {CLAIM_SLOT, CHECK_SLOT, CAS_MANIFEST, DELETE_OWN_SEGMENT}
      \/ rState[q] = REPLAY_WAL /\ rOperation[q] = WRITE) =>
        rPendingValue[q] \in Seq(Values) /\ Len(rPendingValue[q]) >= 1
  /\ rState[q] \in {CLAIM_SLOT, CHECK_SLOT, CAS_MANIFEST, DELETE_OWN_SEGMENT,
                    DELETE_BURNED_SEGMENTS} => rOperation[q] = WRITE
  /\ rState[q] \in WWSt => rAppliedSeq[q] < rCandidateSeq[q] /\ WBurnOK(q)
  /\ rState[q] \in WPendSt => WPendOK(q)
  /\ rState[q] = CAS_MANIFEST => WPRef(q).firstSeq = rCandidateSeq[q]
  /\ rState[q] = CAS_MANIFEST /\ rAppliedSeq[q] = manifest.headSeq => WPresent(q)
  /\ rState[q] \notin WPendSt => rPendingSegment[q] = None
  /\ rState[q] = DELETE_BURNED_SEGMENTS => Len(rBurned[q]) >= 1 /\ WBurnDel(q)
  /\ rState[q] \notin {CLAIM_SLOT, CHECK_SLOT, CAS_MANIFEST, DELETE_OWN_SEGMENT,
                       DELETE_BURNED_SEGMENTS} => rBurned[q] = <<>>
  /\ rState[q] = COMMIT_CHECKPOINT =>
        /\ rOperation[q] = CHECKPOINT
        /\ WCPOK(rPendingCp[q])
        /\ WCP(rManifest[q]) < rPendingCp[q].seq
        /\ \E sr \in rManifest[q].logSegments : sr.lastSeq = rPendingCp[q].seq

WGKeys ==
  \A q1, q2 \in Replicas :
     q1 # q2 /\ rState[q1] \in WPendSt /\ rState[q2] \in WPendSt => WPKey(q1) # WPKey(q2)

WGLS ==
  \A id \in DOMAIN logSegments :
     /\ logSegments[id].attemptKey \in Nat
     /\ logSegments[id].attemptKey < auxAttemptKey
     /\ ValidEntriesType(logSegments[id].entries)

WGCP ==
  \A id \in DOMAIN checkpoints :
     /\ id.attemptKey < auxAttemptKey
     /\ checkpoints[id].seq \in Nat
     /\ ValidEntriesType(checkpoints[id].entries)

WGAux ==
  /\ auxCommitted \in [DOMAIN auxCommitted -> Values]
  /\ DOMAIN auxCommitted \subseteq 1..manifest.headSeq
  /\ manifest.headSeq = 0 \/ manifest.headSeq \in DOMAIN auxCommitted

WGDom == DOMAIN rMachineData = Replicas /\ DOMAIN rPendingSegment = Replicas

WInv ==
  /\ TypeOK
  /\ WGKeys
  /\ WGLS
  /\ WGCP
  /\ WGAux
  /\ WGDom
  /\ WMOK(manifest)
  /\ \A q \in Replicas : WRInv(q)

LEMMA WCPNat == ASSUME NEW M \in ManifestType PROVE WCP(M) \in Nat
  BY DEF WCP, ManifestType, CheckpointRefType

LEMMA WRelSelf == ASSUME manifest \in ManifestType PROVE WMRel(manifest)
  BY WCPNat DEF WMRel, ManifestType

LEMMA WPreFrame ==
  ASSUME NEW ac, NEW ac2, NEW x \in Int, NEW h \in Int, x <= h,
         DOMAIN ac \subseteq DOMAIN ac2,
         \A j \in DOMAIN ac : ac2[j] = ac[j],
         \A j \in DOMAIN ac2 : j \notin DOMAIN ac => h < j,
         DOMAIN ac2 \subseteq Int
  PROVE  WPre(ac2, x) = WPre(ac, x)
<1>1 {j \in DOMAIN ac2 : j <= x} = {j \in DOMAIN ac : j <= x}
  OBVIOUS
<1> QED BY <1>1 DEF WPre

LEMMA WPreType ==
  ASSUME NEW ac, ac \in [DOMAIN ac -> Values], DOMAIN ac \subseteq Nat, NEW x
  PROVE  ValidEntriesType(WPre(ac, x))
  BY DEF WPre, ValidEntriesType

\* Non-overlapping segments: a segment starting at or before the end of s0
\* also ends at or before the end of s0.
LEMMA WTrimLe ==
  ASSUME NEW M, WMStruct(M), NEW s0 \in M.logSegments, NEW sr \in M.logSegments,
         sr.firstSeq <= s0.lastSeq
  PROVE  sr.lastSeq <= s0.lastSeq
<1>1 M.logSegments \subseteq LogSegmentRefType BY DEF WMStruct, ManifestType
<1>2 s0.firstSeq \in Nat /\ s0.lastSeq \in Nat /\ sr.firstSeq \in Nat /\ sr.lastSeq \in Nat
  BY <1>1 DEF LogSegmentRefType
<1>3 CASE sr = s0 BY <1>2, <1>3
<1>4 CASE sr # s0 /\ sr.firstSeq <= s0.firstSeq
  <2>1 sr.lastSeq < s0.firstSeq BY <1>4 DEF WMStruct
  <2>2 s0.firstSeq <= s0.lastSeq BY DEF WMStruct
  <2> QED BY <1>2, <2>1, <2>2
<1>5 CASE sr # s0 /\ s0.firstSeq <= sr.firstSeq
  <2>1 s0.lastSeq < sr.firstSeq BY <1>5 DEF WMStruct
  <2> QED BY <1>2, <2>1
<1> QED BY <1>2, <1>3, <1>4, <1>5

LEMMA WMinSeg ==
  ASSUME NEW S, S \subseteq LogSegmentRefType, NEW a \in Nat, \E sr \in S : sr.lastSeq > a
  PROVE  \E s \in S : /\ s.lastSeq > a
                      /\ ~\E s0 \in S : s0.lastSeq > a /\ s0.lastSeq < s.lastSeq
<1> DEFINE WMinP(n) == \E sr \in S : sr.lastSeq = n /\ n > a
<1>1 PICK sr0 \in S : sr0.lastSeq > a OBVIOUS
<1>2 sr0.lastSeq \in Nat /\ WMinP(sr0.lastSeq) BY <1>1 DEF LogSegmentRefType
<1>3 \E m \in Nat : WMinP(m) /\ \A k \in 0..m-1 : ~WMinP(k)
  <2> HIDE DEF WMinP
  <2> QED BY <1>2, WNI!SmallestNatural
<1>4 PICK m \in Nat : WMinP(m) /\ \A k \in 0..m-1 : ~WMinP(k) BY <1>3
<1>5 PICK s \in S : s.lastSeq = m /\ m > a BY <1>4
<1>6 ~\E s0 \in S : s0.lastSeq > a /\ s0.lastSeq < m
  <2> SUFFICES ASSUME NEW s0 \in S, s0.lastSeq > a, s0.lastSeq < m PROVE FALSE OBVIOUS
  <2>1 s0.lastSeq \in 0..m-1 BY DEF LogSegmentRefType
  <2>2 WMinP(s0.lastSeq) OBVIOUS
  <2> QED BY <2>1, <2>2, <1>4
<1> QED BY <1>5, <1>6

LEMMA WConcatPre ==
  ASSUME NEW ac, DOMAIN ac \subseteq Nat, NEW a \in Nat, NEW f \in Nat, NEW l \in Nat,
         a < f, f <= l, (f..l) \subseteq DOMAIN ac,
         \A j \in DOMAIN ac : a < j /\ j <= l => f <= j
  PROVE  ConcatEntries(WPre(ac, a), WSegE(ac, f, l)) = WPre(ac, l)
<1>1 DOMAIN WPre(ac, a) = {j \in DOMAIN ac : j <= a} BY DEF WPre
<1>2 DOMAIN WSegE(ac, f, l) = f..l BY DEF WSegE
<1>3 /\ ~(\E i \in DOMAIN WPre(ac, a) : i \in DOMAIN WSegE(ac, f, l))
     /\ ~(\E i \in DOMAIN WSegE(ac, f, l) : i \in DOMAIN WPre(ac, a))
  BY <1>1, <1>2
<1>4 ConcatEntries(WPre(ac, a), WSegE(ac, f, l)) = WPre(ac, a) @@ WSegE(ac, f, l)
  BY <1>3 DEF ConcatEntries
<1>5 WPre(ac, a) @@ WSegE(ac, f, l) = WPre(ac, l)
  <2>1 (DOMAIN WPre(ac, a)) \cup (DOMAIN WSegE(ac, f, l)) = {j \in DOMAIN ac : j <= l}
    BY <1>1, <1>2
  <2>2 \A x \in {j \in DOMAIN ac : j <= l} :
          (IF x \in DOMAIN WPre(ac, a) THEN WPre(ac, a)[x] ELSE WSegE(ac, f, l)[x]) = ac[x]
    BY <1>1, <1>2 DEF WPre, WSegE
  <2> HIDE DEF WPre, WSegE
  <2>3 WPre(ac, a) @@ WSegE(ac, f, l) =
         [x \in (DOMAIN WPre(ac, a)) \cup (DOMAIN WSegE(ac, f, l)) |->
            IF x \in DOMAIN WPre(ac, a) THEN WPre(ac, a)[x] ELSE WSegE(ac, f, l)[x]]
    OBVIOUS
  <2>4 [x \in (DOMAIN WPre(ac, a)) \cup (DOMAIN WSegE(ac, f, l)) |->
            IF x \in DOMAIN WPre(ac, a) THEN WPre(ac, a)[x] ELSE WSegE(ac, f, l)[x]]
       = [x \in {j \in DOMAIN ac : j <= l} |-> ac[x]]
    BY <2>1, <2>2
  <2> QED BY <2>3, <2>4 DEF WPre
<1> QED BY <1>4, <1>5

LEMMA WInitInv == Init => WInv
<1> SUFFICES ASSUME Init PROVE WInv OBVIOUS
<1> USE WLabelsDistinct
<1>1 TypeOK
  BY DEF Init, TypeOK, ValidLogSegmentType, ValidCheckpointType, ValidEntriesType,
         ManifestType, ValidPendingSegment, CheckpointIdType
<1>2 WGKeys BY DEF Init, WGKeys, WPendSt
<1>3 WGLS BY DEF Init, WGLS
<1>4 WGCP BY DEF Init, WGCP
<1>5 WGAux BY DEF Init, WGAux
<1>6 WGDom BY DEF Init, WGDom
<1>7 WMOK(manifest)
  <2>1 WCP(manifest) = 0 BY DEF Init, WCP
  <2>2 WMStruct(manifest) BY <2>1 DEF Init, WMStruct, ManifestType
  <2>3 WMStore(manifest) BY <2>1 DEF Init, WMStore
  <2>4 WMRel(manifest) BY WRelSelf DEF Init, ManifestType
  <2> QED BY <2>2, <2>3, <2>4 DEF WMOK
<1>8 ASSUME NEW q \in Replicas PROVE WRInv(q)
  <2>1 rMachineData[q] = WPre(auxCommitted, rAppliedSeq[q])
    BY DEF Init, WPre
  <2>2 WBnd(manifest, rAppliedSeq[q])
    BY DEF Init, WBnd, WCP
  <2> QED BY <2>1, <2>2 DEF Init, WRInv, WAllSt, WWSt, WPendSt
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8 DEF WInv

(***************************************************************************)
(* Frame conditions and frame lemmas.                                      *)
(***************************************************************************)
WAuxExt ==
  /\ DOMAIN auxCommitted \subseteq DOMAIN auxCommitted'
  /\ \A j \in DOMAIN auxCommitted : auxCommitted'[j] = auxCommitted[j]
  /\ \A j \in DOMAIN auxCommitted' : j \notin DOMAIN auxCommitted => manifest.headSeq < j

WCpExt ==
  \A id \in DOMAIN checkpoints : id \in DOMAIN checkpoints' /\ checkpoints'[id] = checkpoints[id]

WLsKeep(id) == id \in DOMAIN logSegments' /\ logSegments'[id] = logSegments[id]

WPendView ==
  \A q \in Replicas : rState'[q] \in WPendSt =>
     \/ rState[q] \in WPendSt /\ WPKey(q)' = WPKey(q)
     \/ auxAttemptKey <= WPKey(q)'

WLocalSame(q) ==
  /\ rState'[q] = rState[q]
  /\ rOperation'[q] = rOperation[q]
  /\ rManifest'[q] = rManifest[q]
  /\ rMachineData'[q] = rMachineData[q]
  /\ rAppliedSeq'[q] = rAppliedSeq[q]
  /\ rPendingValue'[q] = rPendingValue[q]
  /\ rPendingSegment'[q] = rPendingSegment[q]
  /\ rPendingCp'[q] = rPendingCp[q]
  /\ rCandidateSeq'[q] = rCandidateSeq[q]
  /\ rBurned'[q] = rBurned[q]

LEMMA WCSegFrame ==
  ASSUME NEW sr, WCSeg(sr), WGLS, WAuxExt, WPendView, WLsKeep(sr.id),
         auxAttemptKey \in Nat
  PROVE  WCSeg(sr)'
<1>1 sr.id \in DOMAIN logSegments' BY DEF WLsKeep
<1>2 sr.id \in DOMAIN auxCommitted' BY DEF WCSeg, WAuxExt
<1>3 (sr.firstSeq..sr.lastSeq) \subseteq DOMAIN auxCommitted' BY DEF WCSeg, WAuxExt
<1>4 logSegments'[sr.id].entries = WSegE(auxCommitted', sr.firstSeq, sr.lastSeq)
  <2>1 WSegE(auxCommitted', sr.firstSeq, sr.lastSeq) = WSegE(auxCommitted, sr.firstSeq, sr.lastSeq)
    BY DEF WCSeg, WAuxExt, WSegE
  <2> QED BY <2>1 DEF WCSeg, WLsKeep
<1>5 \A q \in Replicas : rState'[q] \in WPendSt => logSegments'[sr.id].attemptKey # WPKey(q)'
  BY DEF WCSeg, WLsKeep, WPendView, WGLS
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF WCSeg

LEMMA WCPOKFrame ==
  ASSUME NEW c, WCPOK(c), c.seq <= manifest.headSeq, manifest.headSeq \in Nat,
         WAuxExt, WCpExt, DOMAIN auxCommitted' \subseteq Int
  PROVE  WCPOK(c)'
<1>1 c.seq \in Nat BY DEF WCPOK, CheckpointRefType
<1>2 WPre(auxCommitted', c.seq) = WPre(auxCommitted, c.seq)
  <2>1 /\ DOMAIN auxCommitted \subseteq DOMAIN auxCommitted'
       /\ \A j \in DOMAIN auxCommitted : auxCommitted'[j] = auxCommitted[j]
       /\ \A j \in DOMAIN auxCommitted' : j \notin DOMAIN auxCommitted => manifest.headSeq < j
    BY DEF WAuxExt
  <2> QED BY <1>1, <2>1, WPreFrame
<1> QED BY <1>2 DEF WCPOK, WCpExt, WAuxExt

LEMMA WMStoreFrame ==
  ASSUME NEW M, WMStruct(M), WMStore(M), M.headSeq <= manifest.headSeq,
         manifest.headSeq \in Nat, auxAttemptKey \in Nat,
         WGLS, WAuxExt, WCpExt, WPendView, DOMAIN auxCommitted' \subseteq Int,
         \A sr \in M.logSegments : WLsKeep(sr.id)
  PROVE  WMStore(M)'
<1>0 M \in ManifestType BY DEF WMStruct
<1>1 M.headSeq = 0 \/ M.headSeq \in DOMAIN auxCommitted'
  BY DEF WMStore, WAuxExt
<1>2 M.checkpoint # None => WCPOK(M.checkpoint)'
  <2> SUFFICES ASSUME M.checkpoint # None PROVE WCPOK(M.checkpoint)' OBVIOUS
  <2>1 WCPOK(M.checkpoint) BY DEF WMStore
  <2>2 M.checkpoint.seq <= manifest.headSeq
    <3>1 M.checkpoint.seq <= M.headSeq BY DEF WMStruct, WCP
    <3>2 M.checkpoint.seq \in Nat /\ M.headSeq \in Nat BY <1>0 DEF ManifestType, CheckpointRefType
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>1, <2>2, WCPOKFrame
<1>3 \A sr \in M.logSegments : WCSeg(sr)'
  <2> SUFFICES ASSUME NEW sr \in M.logSegments PROVE WCSeg(sr)' OBVIOUS
  <2>1 WCSeg(sr) BY DEF WMStore
  <2> QED BY <2>1, WCSegFrame
<1>4 \A j \in DOMAIN auxCommitted' :
        WCP(M) < j /\ j <= M.headSeq =>
           \E sr \in M.logSegments : sr.firstSeq <= j /\ j <= sr.lastSeq
  <2> SUFFICES ASSUME NEW j \in DOMAIN auxCommitted', WCP(M) < j, j <= M.headSeq
               PROVE \E sr \in M.logSegments : sr.firstSeq <= j /\ j <= sr.lastSeq
    OBVIOUS
  <2>1 M.headSeq \in Nat BY <1>0 DEF ManifestType
  <2>2 j \in DOMAIN auxCommitted BY <2>1 DEF WAuxExt
  <2> QED BY <2>2 DEF WMStore
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF WMStore

LEMMA WMRelSame ==
  ASSUME NEW M, WMRel(M), manifest' = manifest
  PROVE  WMRel(M)'
  BY DEF WMRel, WCP

\* Frame for an arbitrary manifest when the current manifest and the
\* committed log do not change.
LEMMA WMOKFrame ==
  ASSUME NEW M, WMOK(M), TypeOK, WGLS, WGAux,
         manifest' = manifest, auxCommitted' = auxCommitted, WCpExt, WPendView,
         \A sr : WCSeg(sr) => WLsKeep(sr.id)
  PROVE  WMOK(M)'
<1>1 WMStruct(M) /\ WMStore(M) /\ WMRel(M) BY DEF WMOK
<1>2 WAuxExt BY DEF WAuxExt
<1>3 manifest.headSeq \in Nat /\ auxAttemptKey \in Nat BY DEF TypeOK, ManifestType
<1>4 DOMAIN auxCommitted' \subseteq Int BY DEF WGAux
<1>5 \A sr \in M.logSegments : WLsKeep(sr.id) BY <1>1 DEF WMStore
<1>6 M.headSeq <= manifest.headSeq BY <1>1 DEF WMRel
<1>7 WMStore(M)' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, WMStoreFrame
<1>8 WMRel(M)' BY <1>1, WMRelSame
<1>9 WMStruct(M)' BY <1>1 DEF WMStruct, WCP
<1> QED BY <1>7, <1>8, <1>9 DEF WMOK

\* Frame for a replica q whose local state does not change, in a step that
\* changes neither the current manifest nor the committed log.
LEMMA WOtherFrame ==
  ASSUME TypeOK, WGLS, WGAux, NEW q \in Replicas, WRInv(q), WLocalSame(q),
         manifest' = manifest, auxCommitted' = auxCommitted,
         WCpExt, auxAttemptKey' \in Nat, auxAttemptKey <= auxAttemptKey',
         WPendView,
         \A sr : WCSeg(sr) => WLsKeep(sr.id),
         rState[q] = CAS_MANIFEST /\ rAppliedSeq[q] = manifest.headSeq => WLsKeep(WPRef(q).id)
  PROVE  WRInv(q)'
<1>0 auxAttemptKey \in Nat /\ manifest.headSeq \in Nat BY DEF TypeOK, ManifestType
<1>a WAuxExt BY DEF WAuxExt
<1>1 rState[q] # IDLE => WMOK(rManifest[q])'
  <2> SUFFICES ASSUME rState[q] # IDLE PROVE WMOK(rManifest[q])' OBVIOUS
  <2>1 PICK M : M = rManifest[q] OBVIOUS
  <2>2 WMOK(M) BY <2>1 DEF WRInv
  <2>3 WMOK(M)' BY <2>2, WMOKFrame
  <2> QED BY <2>1, <2>3 DEF WLocalSame
<1>2 rState[q] = COMMIT_CHECKPOINT => WCPOK(rPendingCp[q])'
  <2> SUFFICES ASSUME rState[q] = COMMIT_CHECKPOINT PROVE WCPOK(rPendingCp[q])' OBVIOUS
  <2>1 PICK c : c = rPendingCp[q] OBVIOUS
  <2>2 WCPOK(c) BY <2>1 DEF WRInv
  <2>3 c.seq <= manifest.headSeq
    <3>1 PICK sr \in rManifest[q].logSegments : sr.lastSeq = c.seq
      BY <2>1 DEF WRInv
    <3>2 WMOK(rManifest[q]) BY WLabelsDistinct DEF WRInv, WAllSt
    <3>3 sr.lastSeq <= rManifest[q].headSeq /\ rManifest[q].headSeq <= manifest.headSeq
      BY <3>2 DEF WMOK, WMStruct, WMRel
    <3>4 rManifest[q] \in ManifestType BY <3>2 DEF WMOK, WMStruct
    <3>5 sr.lastSeq \in Nat /\ rManifest[q].headSeq \in Nat
      BY <3>4 DEF ManifestType, LogSegmentRefType
    <3> QED BY <3>1, <3>3, <3>5, <1>0
  <2>4 DOMAIN auxCommitted' \subseteq Int BY DEF WGAux
  <2>5 WCPOK(c)' BY <2>2, <2>3, <2>4, <1>0, <1>a, WCPOKFrame
  <2> QED BY <2>1, <2>5 DEF WLocalSame
<1>3 rState[q] = CAS_MANIFEST /\ rAppliedSeq[q] = manifest.headSeq => WPresent(q)'
  BY DEF WRInv, WPresent, WLocalSame, WLsKeep, WPRef
<1>4 rState[q] \in WPendSt => WPendOK(q)'
  BY <1>0 DEF WRInv, WPendOK, WLocalSame, WPRef, WPKey
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF WRInv, WLocalSame, WBurnOK, WBurnDel, WPRef

\* Global part of the invariant for steps that do not touch the store,
\* the manifest, the pending segments, or the committed log.
LEMMA WQuietGlobal ==
  ASSUME WInv, NEW r \in Replicas,
         UNCHANGED <<logSegments, checkpoints, manifest, auxCommitted, auxAttemptKey, rPendingSegment>>,
         \A q \in Replicas : rState'[q] \in WPendSt <=> rState[q] \in WPendSt,
         DOMAIN rMachineData' = Replicas,
         \A q \in Replicas : q # r => WLocalSame(q)
  PROVE  /\ WGKeys' /\ WGLS' /\ WGCP' /\ WGAux' /\ WGDom' /\ WMOK(manifest)'
         /\ \A q \in Replicas : q # r => WRInv(q)'
         /\ WPendView /\ WCpExt /\ (\A sr : WCSeg(sr) => WLsKeep(sr.id))
<1>0 /\ TypeOK /\ WGKeys /\ WGLS /\ WGCP /\ WGAux /\ WGDom /\ WMOK(manifest)
     /\ \A q \in Replicas : WRInv(q)
  BY DEF WInv
<1>1 WPendView BY DEF WPendView, WPKey
<1>2 WCpExt BY DEF WCpExt
<1>3 \A sr : WCSeg(sr) => WLsKeep(sr.id) BY DEF WLsKeep, WCSeg
<1>4 WGKeys' BY <1>0 DEF WGKeys, WPKey
<1>5 WGLS' BY <1>0 DEF WGLS
<1>6 WGCP' BY <1>0 DEF WGCP
<1>7 WGAux' BY <1>0 DEF WGAux
<1>8 WGDom' BY <1>0 DEF WGDom
<1>9 WMOK(manifest)'
  <2>1 PICK M : M = manifest OBVIOUS
  <2>2 WMOK(M)' BY <1>0, <1>1, <1>2, <1>3, <2>1, WMOKFrame
  <2> QED BY <2>1, <2>2
<1>10 \A q \in Replicas : q # r => WRInv(q)'
  <2> SUFFICES ASSUME NEW q \in Replicas, q # r PROVE WRInv(q)' OBVIOUS
  <2>1 rState[q] = CAS_MANIFEST /\ rAppliedSeq[q] = manifest.headSeq => WLsKeep(WPRef(q).id)
    BY <1>0 DEF WRInv, WPresent, WLsKeep
  <2>2 auxAttemptKey' \in Nat /\ auxAttemptKey <= auxAttemptKey' BY <1>0 DEF TypeOK
  <2> QED BY <1>0, <1>1, <1>2, <1>3, <2>1, <2>2, WOtherFrame
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10

LEMMA WMOKKeep ==
  ASSUME WInv, NEW q \in Replicas, rState[q] # IDLE, rManifest'[q] = rManifest[q],
         manifest' = manifest, auxCommitted' = auxCommitted, WCpExt, WPendView,
         \A sr : WCSeg(sr) => WLsKeep(sr.id)
  PROVE  WMOK(rManifest[q])'
<1>0 TypeOK /\ WGLS /\ WGAux /\ WRInv(q) BY DEF WInv
<1>1 PICK M : M = rManifest[q] OBVIOUS
<1>2 WMOK(M) BY <1>0, <1>1 DEF WRInv
<1>3 WMOK(M)' BY <1>0, <1>2, WMOKFrame
<1> QED BY <1>1, <1>3

\* The current manifest grows: used for the successful CAS steps.
WMGrow ==
  /\ manifest.headSeq <= manifest'.headSeq
  /\ manifest.version < manifest'.version
  /\ WCP(manifest) <= WCP(manifest')
  /\ \A s \in manifest.logSegments : s \in manifest'.logSegments \/ s.lastSeq <= WCP(manifest')

LEMMA WMRelGrow ==
  ASSUME NEW M \in ManifestType, WMRel(M), WMGrow,
         manifest \in ManifestType, manifest' \in ManifestType
  PROVE  WMRel(M)'
<1>1 /\ M.headSeq \in Nat /\ manifest.headSeq \in Nat /\ manifest'.headSeq \in Nat
     /\ M.version \in Nat /\ manifest.version \in Nat /\ manifest'.version \in Nat
  BY DEF ManifestType
<1>2 WCP(M) \in Nat /\ WCP(manifest) \in Nat /\ WCP(manifest') \in Nat
  BY WCPNat
<1>3 \A s \in M.logSegments : s.lastSeq \in Nat BY DEF ManifestType, LogSegmentRefType
<1>4 M.headSeq <= manifest'.headSeq BY <1>1 DEF WMRel, WMGrow
<1>5 M.version < manifest'.version BY <1>1 DEF WMRel, WMGrow
<1>6 WCP(M) <= WCP(manifest') BY <1>2 DEF WMRel, WMGrow
<1>7 \A s \in M.logSegments : s \in manifest'.logSegments \/ s.lastSeq <= WCP(manifest')
  <2> SUFFICES ASSUME NEW s \in M.logSegments
               PROVE  s \in manifest'.logSegments \/ s.lastSeq <= WCP(manifest')
    OBVIOUS
  <2>1 CASE s \in manifest.logSegments BY <2>1 DEF WMGrow
  <2>2 CASE s.lastSeq <= WCP(manifest) BY <2>2, <1>2, <1>3 DEF WMGrow
  <2> QED BY <2>1, <2>2 DEF WMRel
<1> QED BY <1>4, <1>5, <1>6, <1>7, <1>1 DEF WMRel

LEMMA WBndGrow ==
  ASSUME NEW x \in Nat, WBnd(manifest, x), WMGrow,
         manifest \in ManifestType, manifest' \in ManifestType
  PROVE  WBnd(manifest', x)
<1>1 WCP(manifest) \in Nat /\ WCP(manifest') \in Nat BY WCPNat
<1>2 CASE x <= WCP(manifest) BY <1>1, <1>2 DEF WBnd, WMGrow
<1>3 CASE \E sr \in manifest.logSegments : sr.lastSeq = x
  BY <1>3 DEF WBnd, WMGrow
<1> QED BY <1>2, <1>3 DEF WBnd

\* Frame for a replica q whose local state does not change, in a step where
\* the current manifest grows and the committed log is extended above the
\* old head.
LEMMA WOtherGrow ==
  ASSUME TypeOK, WGLS, WGAux, NEW q \in Replicas, WRInv(q), WLocalSame(q),
         WMGrow, manifest' \in ManifestType,
         WAuxExt, WCpExt, DOMAIN auxCommitted' \subseteq Int,
         auxAttemptKey' \in Nat, auxAttemptKey <= auxAttemptKey',
         WPendView,
         \A sr : WCSeg(sr) => WLsKeep(sr.id),
         rState[q] = CAS_MANIFEST /\ rAppliedSeq[q] = manifest'.headSeq =>
            rAppliedSeq[q] = manifest.headSeq /\ WLsKeep(WPRef(q).id)
  PROVE  WRInv(q)'
<1>0 /\ auxAttemptKey \in Nat /\ manifest.headSeq \in Nat /\ manifest \in ManifestType
     /\ manifest'.headSeq \in Nat /\ rAppliedSeq[q] \in Nat
  BY DEF TypeOK, ManifestType
<1>1 rState[q] # IDLE => WMOK(rManifest[q])'
  <2> SUFFICES ASSUME rState[q] # IDLE PROVE WMOK(rManifest[q])' OBVIOUS
  <2>1 PICK M : M = rManifest[q] OBVIOUS
  <2>2 WMOK(M) BY <2>1 DEF WRInv
  <2>3 WMStruct(M) /\ WMStore(M) /\ WMRel(M) /\ M \in ManifestType BY <2>2 DEF WMOK, WMStruct
  <2>4 M.headSeq <= manifest.headSeq BY <2>3 DEF WMRel
  <2>5 \A sr \in M.logSegments : WLsKeep(sr.id) BY <2>3 DEF WMStore
  <2>6 WMStore(M)' BY <1>0, <2>3, <2>4, <2>5, WMStoreFrame
  <2>7 WMRel(M)' BY <1>0, <2>3, WMRelGrow
  <2>8 WMStruct(M)' BY <2>3 DEF WMStruct, WCP
  <2> QED BY <2>1, <2>6, <2>7, <2>8 DEF WMOK, WLocalSame
<1>2 rState[q] = COMMIT_CHECKPOINT => WCPOK(rPendingCp[q])'
  <2> SUFFICES ASSUME rState[q] = COMMIT_CHECKPOINT PROVE WCPOK(rPendingCp[q])' OBVIOUS
  <2>1 PICK c : c = rPendingCp[q] OBVIOUS
  <2>2 WCPOK(c) BY <2>1 DEF WRInv
  <2>3 c.seq <= manifest.headSeq
    <3>1 PICK sr \in rManifest[q].logSegments : sr.lastSeq = c.seq
      BY <2>1 DEF WRInv
    <3>2 WMOK(rManifest[q]) BY WLabelsDistinct DEF WRInv, WAllSt
    <3>3 sr.lastSeq <= rManifest[q].headSeq /\ rManifest[q].headSeq <= manifest.headSeq
      BY <3>2 DEF WMOK, WMStruct, WMRel
    <3>4 rManifest[q] \in ManifestType BY <3>2 DEF WMOK, WMStruct
    <3>5 sr.lastSeq \in Nat /\ rManifest[q].headSeq \in Nat
      BY <3>4 DEF ManifestType, LogSegmentRefType
    <3> QED BY <3>1, <3>3, <3>5, <1>0
  <2>5 WCPOK(c)' BY <2>2, <2>3, <1>0, WCPOKFrame
  <2> QED BY <2>1, <2>5 DEF WLocalSame
<1>3 rState[q] = CAS_MANIFEST /\ rAppliedSeq[q] = manifest'.headSeq => WPresent(q)'
  BY DEF WRInv, WPresent, WLocalSame, WLsKeep, WPRef
<1>4 rState[q] \in WPendSt => WPendOK(q)'
  BY <1>0 DEF WRInv, WPendOK, WLocalSame, WPRef, WPKey
<1>5 rMachineData'[q] = WPre(auxCommitted', rAppliedSeq'[q])
  <2>1 rAppliedSeq[q] <= manifest.headSeq BY DEF WRInv
  <2>2 /\ DOMAIN auxCommitted \subseteq DOMAIN auxCommitted'
       /\ \A j \in DOMAIN auxCommitted : auxCommitted'[j] = auxCommitted[j]
       /\ \A j \in DOMAIN auxCommitted' : j \notin DOMAIN auxCommitted => manifest.headSeq < j
    BY DEF WAuxExt
  <2>3 WPre(auxCommitted', rAppliedSeq[q]) = WPre(auxCommitted, rAppliedSeq[q])
    BY <1>0, <2>1, <2>2, WPreFrame
  <2> QED BY <2>3 DEF WRInv, WLocalSame
<1>6 rAppliedSeq'[q] <= manifest'.headSeq
  BY <1>0 DEF WRInv, WLocalSame, WMGrow
<1>7 WBnd(manifest', rAppliedSeq'[q])
  <2>1 WBnd(manifest', rAppliedSeq[q]) BY <1>0, WBndGrow DEF WRInv
  <2> QED BY <2>1 DEF WLocalSame
<1>8 rState[q] = DELETE_BURNED_SEGMENTS => WBurnDel(q)'
  <2> SUFFICES ASSUME rState[q] = DELETE_BURNED_SEGMENTS PROVE WBurnDel(q)' OBVIOUS
  <2>1 WBurnDel(q) BY DEF WRInv
  <2>2 rBurned[q] \in Seq(BurnedType) BY DEF TypeOK
  <2>3 \A i \in 1..Len(rBurned[q]) : rBurned[q][i].id \in Nat BY <2>2 DEF BurnedType
  <2> QED BY <2>1, <2>3, <1>0 DEF WBurnDel, WLocalSame, WAuxExt, WMGrow
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8
        DEF WRInv, WLocalSame, WBurnOK, WPRef

LEMMA WActStartReplica ==
  ASSUME WInv, NEW r \in Replicas, StartReplica(r)
  PROVE  WInv'
<1> USE WLabelsDistinct
<1>0 /\ TypeOK /\ WGKeys /\ WGLS /\ WGCP /\ WGAux /\ WGDom /\ WMOK(manifest)
     /\ \A q \in Replicas : WRInv(q)
  BY DEF WInv
<1>1 /\ rState[r] = IDLE
     /\ rManifest' = [rManifest EXCEPT ![r] = manifest]
     /\ rAppliedSeq[r] = manifest.headSeq =>
           rState' = [rState EXCEPT ![r] = READY] /\ rOperation' = [rOperation EXCEPT ![r] = READY]
     /\ rAppliedSeq[r] # manifest.headSeq =>
           rState' = [rState EXCEPT ![r] = REPLAY_WAL] /\ rOperation' = [rOperation EXCEPT ![r] = REPLICATE]
     /\ UNCHANGED <<logSegments, manifest, checkpoints, auxUsedValues, auxAttemptKey, auxCommitted,
                    rPendingValue, rPendingSegment, rPendingCp, rMachineData, rAppliedSeq, rBurned,
                    rCandidateSeq>>
  BY DEF StartReplica, RefreshManifest, IsCaughtUp, TransitionToReady, TransitionToReplayWAL,
         storeVars, auxVars
<1>2 \A q \in Replicas : q # r => WLocalSame(q)
  BY <1>0, <1>1 DEF WLocalSame, TypeOK
<1>3 \A q \in Replicas : rState'[q] \in WPendSt <=> rState[q] \in WPendSt
  BY <1>0, <1>1 DEF TypeOK, WPendSt
<1>4 /\ WGKeys' /\ WGLS' /\ WGCP' /\ WGAux' /\ WGDom' /\ WMOK(manifest)'
     /\ \A q \in Replicas : q # r => WRInv(q)'
     /\ WPendView /\ WCpExt /\ (\A sr : WCSeg(sr) => WLsKeep(sr.id))
  BY <1>0, <1>1, <1>2, <1>3, WQuietGlobal DEF WGDom, WInv
<1>5 TypeOK'
  BY <1>0, <1>1 DEF TypeOK
<1>6 WRInv(r)'
  <2>1 WRInv(r) BY <1>0
  <2>2 rManifest'[r] = manifest BY <1>0, <1>1 DEF TypeOK
  <2>3 WMOK(rManifest[r])' BY <1>1, <1>4, <2>2
  <2> QED BY <2>1, <2>2, <2>3, <1>0, <1>1 DEF WRInv, WPendSt, WWSt, WAllSt, TypeOK
<1> QED BY <1>4, <1>5, <1>6 DEF WInv

LEMMA WActStartReplicate ==
  ASSUME WInv, NEW r \in Replicas, StartReplicate(r)
  PROVE  WInv'
<1> USE WLabelsDistinct
<1>0 /\ TypeOK /\ WGKeys /\ WGLS /\ WGCP /\ WGAux /\ WGDom /\ WMOK(manifest)
     /\ \A q \in Replicas : WRInv(q)
  BY DEF WInv
<1>1 /\ rState[r] = READY
     /\ rManifest' = [rManifest EXCEPT ![r] = manifest]
     /\ rAppliedSeq[r] = manifest.headSeq => UNCHANGED <<rState, rOperation>>
     /\ rAppliedSeq[r] # manifest.headSeq =>
           rState' = [rState EXCEPT ![r] = REPLAY_WAL] /\ rOperation' = [rOperation EXCEPT ![r] = REPLICATE]
     /\ UNCHANGED <<logSegments, manifest, checkpoints, auxUsedValues, auxAttemptKey, auxCommitted,
                    rPendingValue, rPendingSegment, rPendingCp, rMachineData, rAppliedSeq, rBurned,
                    rCandidateSeq>>
  BY DEF StartReplicate, RefreshManifest, IsCaughtUp, TransitionToReplayWAL, storeVars, auxVars
<1>2 \A q \in Replicas : q # r => WLocalSame(q)
  BY <1>0, <1>1 DEF WLocalSame, TypeOK
<1>3 \A q \in Replicas : rState'[q] \in WPendSt <=> rState[q] \in WPendSt
  BY <1>0, <1>1 DEF TypeOK, WPendSt
<1>4 /\ WGKeys' /\ WGLS' /\ WGCP' /\ WGAux' /\ WGDom' /\ WMOK(manifest)'
     /\ \A q \in Replicas : q # r => WRInv(q)'
     /\ WPendView /\ WCpExt /\ (\A sr : WCSeg(sr) => WLsKeep(sr.id))
  BY <1>0, <1>1, <1>2, <1>3, WQuietGlobal DEF WGDom, WInv
<1>5 TypeOK'
  BY <1>0, <1>1 DEF TypeOK
<1>6 WRInv(r)'
  <2>1 WRInv(r) BY <1>0
  <2>2 rManifest'[r] = manifest BY <1>0, <1>1 DEF TypeOK
  <2>3 WMOK(rManifest[r])' BY <1>1, <1>4, <2>2
  <2> QED BY <2>1, <2>2, <2>3, <1>0, <1>1 DEF WRInv, WPendSt, WWSt, WAllSt, TypeOK
<1> QED BY <1>4, <1>5, <1>6 DEF WInv

LEMMA WActStartPublish ==
  ASSUME WInv, NEW r \in Replicas, NEW v \in SUBSET Values, StartPublish(r, v)
  PROVE  WInv'
<1> USE WLabelsDistinct
<1>0 /\ TypeOK /\ WGKeys /\ WGLS /\ WGCP /\ WGAux /\ WGDom /\ WMOK(manifest)
     /\ \A q \in Replicas : WRInv(q)
  BY DEF WInv
<1>1 /\ rState[r] = READY
     /\ v # {}
     /\ rManifest[r].version = manifest.version
     /\ rAppliedSeq[r] = rManifest[r].headSeq
     /\ rCandidateSeq' = [rCandidateSeq EXCEPT ![r] = rManifest[r].headSeq + 1]
     /\ rState' = [rState EXCEPT ![r] = CLAIM_SLOT]
     /\ rOperation' = [rOperation EXCEPT ![r] = WRITE]
     /\ rPendingValue' = [rPendingValue EXCEPT ![r] = SetToSeq(v)]
     /\ auxUsedValues' = auxUsedValues \union v
     /\ UNCHANGED <<logSegments, manifest, checkpoints, auxAttemptKey, auxCommitted, rManifest,
                    rAppliedSeq, rPendingSegment, rPendingCp, rMachineData, rBurned>>
  BY DEF StartPublish, IsCaughtUp, storeVars
<1>2 \A q \in Replicas : q # r => WLocalSame(q)
  BY <1>0, <1>1 DEF WLocalSame, TypeOK
<1>3 \A q \in Replicas : rState'[q] \in WPendSt <=> rState[q] \in WPendSt
  BY <1>0, <1>1 DEF TypeOK, WPendSt
<1>4 /\ WGKeys' /\ WGLS' /\ WGCP' /\ WGAux' /\ WGDom' /\ WMOK(manifest)'
     /\ \A q \in Replicas : q # r => WRInv(q)'
     /\ WPendView /\ WCpExt /\ (\A sr : WCSeg(sr) => WLsKeep(sr.id))
  BY <1>0, <1>1, <1>2, <1>3, WQuietGlobal DEF WGDom, WInv
<1>5 SetToSeq(v) \in Seq(Values) /\ Len(SetToSeq(v)) >= 1
  BY <1>1, WSetToSeqType
<1>6 WRInv(r) BY <1>0
<1>7 WMOK(rManifest[r]) /\ rManifest[r] \in ManifestType
  BY <1>1, <1>6 DEF WRInv, WMOK, WMStruct
<1>8 TypeOK'
  BY <1>0, <1>1, <1>5, <1>7 DEF TypeOK, ManifestType
<1>9 WRInv(r)'
  <2>1 WMOK(rManifest[r])' BY <1>1, <1>4, WMOKKeep
  <2>2 rBurned[r] = <<>> BY <1>1, <1>6 DEF WRInv
  <2>3 WBurnOK(r)' BY <2>2, <1>1 DEF WBurnOK
  <2>4 rManifest[r].headSeq \in Nat BY <1>7 DEF ManifestType
  <2> QED BY <1>0, <1>1, <1>5, <1>6, <2>1, <2>3, <2>4 DEF WRInv, WPendSt, WWSt, WAllSt, TypeOK
<1> QED BY <1>4, <1>8, <1>9 DEF WInv

LEMMA WActCheckSlot ==
  ASSUME WInv, NEW r \in Replicas, CheckSlot(r)
  PROVE  WInv'
<1> USE WLabelsDistinct
<1>0 /\ TypeOK /\ WGKeys /\ WGLS /\ WGCP /\ WGAux /\ WGDom /\ WMOK(manifest)
     /\ \A q \in Replicas : WRInv(q)
  BY DEF WInv
<1>1 /\ rState[r] = CHECK_SLOT
     /\ rManifest' = [rManifest EXCEPT ![r] = manifest]
     /\ UNCHANGED <<logSegments, manifest, checkpoints, auxUsedValues, auxAttemptKey, auxCommitted,
                    rAppliedSeq, rPendingSegment, rMachineData, rPendingCp>>
  BY DEF CheckSlot, RefreshManifest, storeVars, auxVars
<1>a WRInv(r) BY <1>0
<1>b /\ rAppliedSeq[r] = rManifest[r].headSeq
     /\ rAppliedSeq[r] < rCandidateSeq[r]
     /\ rAppliedSeq[r] <= manifest.headSeq
     /\ WBurnOK(r)
     /\ rOperation[r] = WRITE
     /\ rPendingValue[r] \in Seq(Values) /\ Len(rPendingValue[r]) >= 1
     /\ rPendingSegment[r] = None
  BY <1>1, <1>a DEF WRInv, WWSt, WPendSt
<1>c rAppliedSeq[r] \in Nat /\ rCandidateSeq[r] \in Nat /\ manifest.headSeq \in Nat
  BY <1>0 DEF TypeOK, ManifestType
<1>d WBnd(manifest, rAppliedSeq[r]) BY <1>a DEF WRInv
\* The three branches of the CASE.
<1>e \/ /\ rAppliedSeq[r] < manifest.headSeq
        /\ rState' = [rState EXCEPT ![r] = REPLAY_WAL]
        /\ rBurned' = [rBurned EXCEPT ![r] = <<>>]
        /\ rCandidateSeq' = [rCandidateSeq EXCEPT ![r] = manifest.headSeq + 1]
        /\ UNCHANGED <<rOperation, rPendingValue>>
     \/ /\ rAppliedSeq[r] = manifest.headSeq
        /\ rCandidateSeq[r] \notin DOMAIN logSegments
        /\ rState' = [rState EXCEPT ![r] = CLAIM_SLOT]
        /\ UNCHANGED <<rOperation, rPendingValue, rCandidateSeq, rBurned>>
     \/ /\ rAppliedSeq[r] = manifest.headSeq
        /\ rCandidateSeq[r] \in DOMAIN logSegments
        /\ rBurned' = [rBurned EXCEPT ![r] = Append(rBurned[r],
                          [id |-> rCandidateSeq[r], attemptKey |-> logSegments[rCandidateSeq[r]].attemptKey])]
        /\ rCandidateSeq' = [rCandidateSeq EXCEPT ![r] = rCandidateSeq[r] + 1]
        /\ rState' = [rState EXCEPT ![r] = CLAIM_SLOT]
        /\ UNCHANGED <<rOperation, rPendingValue>>
  <2>1 CASE rAppliedSeq[r] < manifest.headSeq
    BY <2>1 DEF CheckSlot
  <2>2 CASE ~(rAppliedSeq[r] < manifest.headSeq) /\ rCandidateSeq[r] \notin DOMAIN logSegments
    <3>a rAppliedSeq[r] = manifest.headSeq /\ rCandidateSeq[r] > manifest.headSeq BY <2>2, <1>b, <1>c
    <3> QED BY <2>2, <3>a DEF CheckSlot
  <2>3 CASE ~(rAppliedSeq[r] < manifest.headSeq) /\ rCandidateSeq[r] \in DOMAIN logSegments
    <3>a rAppliedSeq[r] = manifest.headSeq /\ rCandidateSeq[r] > manifest.headSeq BY <2>3, <1>b, <1>c
    <3> QED BY <2>3, <3>a DEF CheckSlot
  <2> QED BY <2>1, <2>2, <2>3
<1>2 \A q \in Replicas : q # r => WLocalSame(q)
  BY <1>0, <1>1, <1>e DEF WLocalSame, TypeOK
<1>3 \A q \in Replicas : rState'[q] \in WPendSt <=> rState[q] \in WPendSt
  BY <1>0, <1>1, <1>e DEF TypeOK, WPendSt
<1>4 /\ WGKeys' /\ WGLS' /\ WGCP' /\ WGAux' /\ WGDom' /\ WMOK(manifest)'
     /\ \A q \in Replicas : q # r => WRInv(q)'
     /\ WPendView /\ WCpExt /\ (\A sr : WCSeg(sr) => WLsKeep(sr.id))
  BY <1>0, <1>1, <1>2, <1>3, WQuietGlobal DEF WGDom, WInv
<1>f rManifest'[r] = manifest /\ WMOK(rManifest[r])'
  BY <1>0, <1>1, <1>4 DEF TypeOK
<1>g CASE rAppliedSeq[r] < manifest.headSeq
  <2>1 /\ rState' = [rState EXCEPT ![r] = REPLAY_WAL]
       /\ rBurned' = [rBurned EXCEPT ![r] = <<>>]
       /\ rCandidateSeq' = [rCandidateSeq EXCEPT ![r] = manifest.headSeq + 1]
       /\ UNCHANGED <<rOperation, rPendingValue>>
    BY <1>e, <1>g
  <2>2 TypeOK' BY <1>0, <1>1, <1>c, <2>1 DEF TypeOK
  <2>3 WRInv(r)'
    BY <1>0, <1>1, <1>a, <1>b, <1>c, <1>d, <1>f, <2>1 DEF WRInv, WPendSt, WWSt, WAllSt, TypeOK
  <2> QED BY <1>4, <2>2, <2>3 DEF WInv
<1>h CASE rAppliedSeq[r] = manifest.headSeq /\ rCandidateSeq[r] \notin DOMAIN logSegments
  <2>1 /\ rState' = [rState EXCEPT ![r] = CLAIM_SLOT]
       /\ UNCHANGED <<rOperation, rPendingValue, rCandidateSeq, rBurned>>
    BY <1>e, <1>h
  <2>2 TypeOK' BY <1>0, <1>1, <2>1 DEF TypeOK
  <2>3 WBurnOK(r)' BY <1>1, <1>b, <2>1 DEF WBurnOK
  <2>4 WRInv(r)'
    BY <1>0, <1>1, <1>a, <1>b, <1>c, <1>d, <1>f, <1>h, <2>1, <2>3 DEF WRInv, WPendSt, WWSt, WAllSt, TypeOK
  <2> QED BY <1>4, <2>2, <2>4 DEF WInv
<1>i CASE rAppliedSeq[r] = manifest.headSeq /\ rCandidateSeq[r] \in DOMAIN logSegments
  <2> DEFINE WbNew == [id |-> rCandidateSeq[r], attemptKey |-> logSegments[rCandidateSeq[r]].attemptKey]
  <2>1 /\ rBurned' = [rBurned EXCEPT ![r] = Append(rBurned[r], WbNew)]
       /\ rCandidateSeq' = [rCandidateSeq EXCEPT ![r] = rCandidateSeq[r] + 1]
       /\ rState' = [rState EXCEPT ![r] = CLAIM_SLOT]
       /\ UNCHANGED <<rOperation, rPendingValue>>
    BY <1>e, <1>i
  <2>2 WbNew \in BurnedType BY <1>0, <1>c, <1>i DEF WGLS, BurnedType
  <2>3 TypeOK' BY <1>0, <1>1, <1>c, <2>1, <2>2 DEF TypeOK
  <2>4 rBurned[r] \in Seq(BurnedType) BY <1>0 DEF TypeOK
  <2>5 WBurnOK(r)'
    <3>1 rBurned'[r] = Append(rBurned[r], WbNew) BY <2>1, <1>0 DEF TypeOK
    <3>2 Len(rBurned'[r]) = Len(rBurned[r]) + 1 BY <3>1, <2>4
    <3>3 \A i \in 1..Len(rBurned[r]) : rBurned'[r][i] = rBurned[r][i] BY <3>1, <2>4
    <3>4 rBurned'[r][Len(rBurned[r]) + 1] = WbNew BY <3>1, <2>4
    <3>5 rCandidateSeq'[r] = rCandidateSeq[r] + 1 /\ rAppliedSeq'[r] = rAppliedSeq[r]
      BY <2>1, <1>1, <1>0 DEF TypeOK
    <3>6 \A i \in 1..Len(rBurned[r]) : rAppliedSeq[r] < rBurned[r][i].id /\ rBurned[r][i].id < rCandidateSeq[r]
      BY <1>b DEF WBurnOK
    <3>7 rAppliedSeq[r] < WbNew.id /\ WbNew.id < rCandidateSeq[r] + 1 BY <1>b, <1>c, <1>i
    <3>8 \A i \in 1..Len(rBurned[r]) : rBurned[r][i].id \in Int
      BY <2>4 DEF BurnedType
    <3> QED BY <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <1>c, <2>4 DEF WBurnOK
  <2>6 WRInv(r)'
    BY <1>0, <1>1, <1>a, <1>b, <1>c, <1>d, <1>f, <1>i, <2>1, <2>5 DEF WRInv, WPendSt, WWSt, WAllSt, TypeOK
  <2> QED BY <1>4, <2>3, <2>6 DEF WInv
<1> QED BY <1>b, <1>c, <1>g, <1>h, <1>i

LEMMA WActReplayWAL ==
  ASSUME WInv, NEW r \in Replicas, ReplayWAL(r)
  PROVE  WInv'
<1> USE WLabelsDistinct
<1>0 /\ TypeOK /\ WGKeys /\ WGLS /\ WGCP /\ WGAux /\ WGDom /\ WMOK(manifest)
     /\ \A q \in Replicas : WRInv(q)
  BY DEF WInv
<1>1 /\ rState[r] = REPLAY_WAL
     /\ UNCHANGED <<logSegments, manifest, checkpoints, auxUsedValues, auxAttemptKey, auxCommitted>>
  BY DEF ReplayWAL, storeVars, auxVars
<1>a WRInv(r) BY <1>0
<1>2 /\ WMOK(rManifest[r]) /\ WBnd(rManifest[r], rAppliedSeq[r])
     /\ rAppliedSeq[r] <= rManifest[r].headSeq
     /\ rOperation[r] \in {REPLICATE, WRITE}
     /\ rAppliedSeq[r] <= manifest.headSeq
     /\ rMachineData[r] = WPre(auxCommitted, rAppliedSeq[r])
     /\ WBnd(manifest, rAppliedSeq[r])
     /\ rPendingSegment[r] = None
     /\ rBurned[r] = <<>>
     /\ rOperation[r] = WRITE =>
          /\ rCandidateSeq[r] = rManifest[r].headSeq + 1
          /\ rPendingValue[r] \in Seq(Values) /\ Len(rPendingValue[r]) >= 1
  BY <1>1, <1>a DEF WRInv, WPendSt
<1>3 /\ rManifest[r] \in ManifestType
     /\ WMStruct(rManifest[r]) /\ WMStore(rManifest[r]) /\ WMRel(rManifest[r])
  BY <1>2 DEF WMOK, WMStruct
<1>4 /\ rAppliedSeq[r] \in Nat /\ rManifest[r].headSeq \in Nat /\ manifest.headSeq \in Nat
     /\ DOMAIN auxCommitted \subseteq Nat /\ WCP(rManifest[r]) \in Nat
  BY <1>0, <1>3, WCPNat DEF TypeOK, ManifestType, WGAux
<1>5 \A sr \in rManifest[r].logSegments : WCSeg(sr) BY <1>3 DEF WMStore
<1>7 CASE rAppliedSeq[r] = rManifest[r].headSeq
  <2>1 CompleteReplay(r) BY <1>7 DEF ReplayWAL, ShouldCompleteReplay
  <2>2 /\ UNCHANGED <<rPendingValue, rManifest, rMachineData, rPendingCp, rAppliedSeq,
                      rPendingSegment, rBurned, rCandidateSeq>>
       /\ rOperation[r] = WRITE =>
             rState' = [rState EXCEPT ![r] = CLAIM_SLOT] /\ rOperation' = [rOperation EXCEPT ![r] = WRITE]
       /\ rOperation[r] = REPLICATE =>
             rState' = [rState EXCEPT ![r] = READY] /\ rOperation' = [rOperation EXCEPT ![r] = READY]
    BY <2>1 DEF CompleteReplay, StateAfterReplay, OpAfterReplay
  <2>3 \A q \in Replicas : q # r => WLocalSame(q)
    BY <1>0, <1>1, <1>2, <2>2 DEF WLocalSame, TypeOK
  <2>4 \A q \in Replicas : rState'[q] \in WPendSt <=> rState[q] \in WPendSt
    BY <1>0, <1>1, <1>2, <2>2 DEF TypeOK, WPendSt
  <2>5 /\ WGKeys' /\ WGLS' /\ WGCP' /\ WGAux' /\ WGDom' /\ WMOK(manifest)'
       /\ \A q \in Replicas : q # r => WRInv(q)'
       /\ WPendView /\ WCpExt /\ (\A sr : WCSeg(sr) => WLsKeep(sr.id))
    BY <1>0, <1>1, <2>2, <2>3, <2>4, WQuietGlobal DEF WGDom, WInv
  <2>6 TypeOK' BY <1>0, <1>1, <1>2, <2>2 DEF TypeOK
  <2>7 WMOK(rManifest[r])' BY <1>1, <2>2, <2>5, WMOKKeep
  <2>8 WBurnOK(r)' BY <1>2, <2>2 DEF WBurnOK
  <2>9 WRInv(r)'
    BY <1>0, <1>1, <1>2, <1>4, <1>7, <2>2, <2>7, <2>8 DEF WRInv, WPendSt, WWSt, WAllSt, TypeOK
  <2> QED BY <2>5, <2>6, <2>9 DEF WInv
<1>8 CASE rAppliedSeq[r] # rManifest[r].headSeq /\ ShouldLoadCheckpoint(r)
  <2> DEFINE WcRep == rManifest[r].checkpoint
  <2>1 LoadCheckpoint(r) BY <1>8 DEF ReplayWAL, ShouldCompleteReplay
  <2>2 WcRep # None /\ rAppliedSeq[r] < WcRep.seq BY <1>8 DEF ShouldLoadCheckpoint
  <2>3 WCPOK(WcRep) BY <1>3, <2>2 DEF WMStore
  <2>4 /\ WcRep.id \in DOMAIN checkpoints
       /\ checkpoints[WcRep.id].seq = WcRep.seq
       /\ checkpoints[WcRep.id].entries = WPre(auxCommitted, WcRep.seq)
       /\ WcRep \in CheckpointRefType
    BY <2>3 DEF WCPOK
  <2>5 /\ rMachineData' = [rMachineData EXCEPT ![r] = WPre(auxCommitted, WcRep.seq)]
       /\ rAppliedSeq' = [rAppliedSeq EXCEPT ![r] = WcRep.seq]
       /\ UNCHANGED <<rOperation, rState, rPendingValue, rManifest, rPendingSegment, rPendingCp,
                      rBurned, rCandidateSeq>>
    BY <2>1, <2>4 DEF LoadCheckpoint, ReadCheckpoint
  <2>6 WCP(rManifest[r]) = WcRep.seq BY <2>2 DEF WCP
  <2>7 /\ WcRep.seq \in Nat
       /\ WcRep.seq <= rManifest[r].headSeq
       /\ WcRep.seq <= manifest.headSeq
       /\ WcRep.seq <= WCP(manifest)
    BY <1>3, <1>4, <2>4, <2>6 DEF WMStruct, WMRel, CheckpointRefType
  <2>8 WBnd(manifest, WcRep.seq) /\ WBnd(rManifest[r], WcRep.seq)
    BY <2>6, <2>7 DEF WBnd
  <2>9 \A q \in Replicas : q # r => WLocalSame(q)
    BY <1>0, <1>1, <2>5 DEF WLocalSame, TypeOK, WGDom
  <2>10 \A q \in Replicas : rState'[q] \in WPendSt <=> rState[q] \in WPendSt
    BY <2>5
  <2>11 /\ WGKeys' /\ WGLS' /\ WGCP' /\ WGAux' /\ WGDom' /\ WMOK(manifest)'
        /\ \A q \in Replicas : q # r => WRInv(q)'
        /\ WPendView /\ WCpExt /\ (\A sr : WCSeg(sr) => WLsKeep(sr.id))
    BY <1>0, <1>1, <2>5, <2>9, <2>10, WQuietGlobal DEF WGDom, WInv
  <2>12 ValidEntriesType(WPre(auxCommitted, WcRep.seq)) BY <1>0, WPreType DEF WGAux
  <2>13 TypeOK' BY <1>0, <1>1, <2>5, <2>7, <2>12 DEF TypeOK, WGDom
  <2>14 WMOK(rManifest[r])' BY <1>1, <2>5, <2>11, WMOKKeep
  <2>15 WRInv(r)'
    BY <1>0, <1>1, <1>2, <1>4, <2>2, <2>5, <2>7, <2>8, <2>14 DEF WRInv, WPendSt, WWSt, WAllSt, TypeOK, WGDom
  <2> QED BY <2>11, <2>13, <2>15 DEF WInv
<1>9 CASE rAppliedSeq[r] # rManifest[r].headSeq /\ ~ShouldLoadCheckpoint(r)
  <2> DEFINE WMRep == rManifest[r]
             WaRep == rAppliedSeq[r]
             WsRep == NextSegmentRef(r)
  <2>1 WCP(WMRep) <= WaRep
    <3>1 CASE WMRep.checkpoint = None BY <3>1, <1>4 DEF WCP
    <3>2 CASE WMRep.checkpoint # None
      <4>1 WMRep.checkpoint \in CheckpointRefType BY <3>2, <1>3 DEF ManifestType
      <4>2 WMRep.checkpoint.seq \in Nat BY <4>1 DEF CheckpointRefType
      <4> QED BY <3>2, <1>9, <4>2, <1>4 DEF WCP, ShouldLoadCheckpoint
    <3> QED BY <3>1, <3>2
  <2>2 WaRep < WMRep.headSeq BY <1>2, <1>4, <1>9
  <2>3 WMRep.headSeq \in DOMAIN auxCommitted BY <1>3, <2>2, <1>4 DEF WMStore
  <2>4 ShouldLoadNextSegment(r)
    <3>1 WCP(WMRep) < WMRep.headSeq BY <2>1, <2>2, <1>4
    <3>2 PICK sr \in WMRep.logSegments : sr.firstSeq <= WMRep.headSeq /\ WMRep.headSeq <= sr.lastSeq
      BY <3>1, <2>3, <1>3, <1>4 DEF WMStore
    <3>3 sr.lastSeq \in Nat BY <1>3 DEF ManifestType, LogSegmentRefType
    <3> QED BY <3>2, <3>3, <2>2, <1>4 DEF ShouldLoadNextSegment
  <2>5 ReplayNextSegment(r) BY <1>9, <2>4 DEF ReplayWAL, ShouldCompleteReplay
  <2>6 WMRep.logSegments \subseteq LogSegmentRefType BY <1>3 DEF ManifestType
  <2>7 \E s1 \in WMRep.logSegments :
          /\ s1.lastSeq > WaRep
          /\ ~\E s0 \in WMRep.logSegments : s0.lastSeq > WaRep /\ s0.lastSeq < s1.lastSeq
    BY <2>4, <2>6, <1>4, WMinSeg DEF ShouldLoadNextSegment
  <2>8 /\ WsRep \in WMRep.logSegments
       /\ WsRep.lastSeq > WaRep
       /\ ~\E s0 \in WMRep.logSegments : s0.lastSeq > WaRep /\ s0.lastSeq < WsRep.lastSeq
    BY <2>7 DEF NextSegmentRef
  <2>9 /\ WsRep \in LogSegmentRefType /\ WsRep.id = WsRep.firstSeq /\ 1 <= WsRep.firstSeq
       /\ WsRep.firstSeq <= WsRep.lastSeq /\ WsRep.lastSeq <= WMRep.headSeq /\ WCP(WMRep) < WsRep.firstSeq
       /\ WCSeg(WsRep)
    BY <2>8, <2>6, <1>3, <1>5 DEF WMStruct
  <2>10 WsRep.firstSeq \in Nat /\ WsRep.lastSeq \in Nat BY <2>9 DEF LogSegmentRefType
  <2>11 WaRep < WsRep.firstSeq
    <3>1 CASE WaRep <= WCP(WMRep) BY <3>1, <2>9, <2>10, <1>4
    <3>2 CASE \E s1 \in WMRep.logSegments : s1.lastSeq = WaRep
      <4>1 PICK s1 \in WMRep.logSegments : s1.lastSeq = WaRep BY <3>2
      <4>2 SUFFICES ASSUME WsRep.firstSeq <= WaRep PROVE FALSE BY <2>10, <1>4
      <4>3 WsRep.lastSeq <= s1.lastSeq BY <4>1, <4>2, <2>8, <1>3, WTrimLe
      <4> QED BY <4>1, <4>3, <2>8, <2>10, <1>4
    <3> QED BY <3>1, <3>2, <1>2 DEF WBnd
  <2>12 \A j \in DOMAIN auxCommitted : WaRep < j /\ j <= WsRep.lastSeq => WsRep.firstSeq <= j
    <3> SUFFICES ASSUME NEW j \in DOMAIN auxCommitted, WaRep < j, j <= WsRep.lastSeq, j < WsRep.firstSeq
                 PROVE FALSE
      BY <1>4, <2>10
    <3>0 j \in Nat BY <1>4
    <3>1 WCP(WMRep) < j /\ j <= WMRep.headSeq BY <2>1, <2>9, <1>4, <2>10, <3>0
    <3>2 PICK s2 \in WMRep.logSegments : s2.firstSeq <= j /\ j <= s2.lastSeq
      BY <3>1, <1>3 DEF WMStore
    <3>3 s2.firstSeq \in Nat /\ s2.lastSeq \in Nat BY <2>6 DEF LogSegmentRefType
    <3>4 s2.lastSeq > WaRep BY <3>2, <3>3, <3>0, <1>4
    <3>5 ~(s2.lastSeq < WsRep.lastSeq) BY <3>4, <2>8
    <3>6 s2 # WsRep /\ s2.firstSeq <= WsRep.firstSeq BY <3>2, <3>3, <3>0, <2>10
    <3>7 s2.lastSeq < WsRep.firstSeq BY <3>6, <1>3, <2>8 DEF WMStruct
    <3> QED BY <3>5, <3>7, <2>9, <2>10, <3>3
  <2>13 /\ ReadLogSegment(WsRep.id) = logSegments[WsRep.id]
        /\ logSegments[WsRep.id].entries = WSegE(auxCommitted, WsRep.firstSeq, WsRep.lastSeq)
        /\ (WsRep.firstSeq..WsRep.lastSeq) \subseteq DOMAIN auxCommitted
    BY <2>9 DEF ReadLogSegment, WCSeg
  <2>14 ConcatEntries(WPre(auxCommitted, WaRep), WSegE(auxCommitted, WsRep.firstSeq, WsRep.lastSeq))
          = WPre(auxCommitted, WsRep.lastSeq)
    BY <2>10, <2>11, <2>12, <2>13, <1>4, <2>9, WConcatPre
  <2>15 /\ rMachineData' = [rMachineData EXCEPT ![r] = WPre(auxCommitted, WsRep.lastSeq)]
        /\ rAppliedSeq' = [rAppliedSeq EXCEPT ![r] = WsRep.lastSeq]
        /\ UNCHANGED <<rOperation, rState, rPendingValue, rManifest, rPendingCp,
                       rPendingSegment, rBurned, rCandidateSeq>>
    BY <2>5, <2>13, <2>14, <1>2 DEF ReplayNextSegment
  <2>16 /\ WsRep.lastSeq <= manifest.headSeq
        /\ WBnd(manifest, WsRep.lastSeq)
        /\ WBnd(WMRep, WsRep.lastSeq)
    <3>1 WMRep.headSeq <= manifest.headSeq BY <1>3 DEF WMRel
    <3>2 WsRep \in manifest.logSegments \/ WsRep.lastSeq <= WCP(manifest) BY <1>3, <2>8 DEF WMRel
    <3> QED BY <3>1, <3>2, <2>8, <2>9, <2>10, <1>4 DEF WBnd
  <2>17 \A q \in Replicas : q # r => WLocalSame(q)
    BY <1>0, <1>1, <2>15 DEF WLocalSame, TypeOK, WGDom
  <2>18 \A q \in Replicas : rState'[q] \in WPendSt <=> rState[q] \in WPendSt
    BY <2>15
  <2>19 /\ WGKeys' /\ WGLS' /\ WGCP' /\ WGAux' /\ WGDom' /\ WMOK(manifest)'
        /\ \A q \in Replicas : q # r => WRInv(q)'
        /\ WPendView /\ WCpExt /\ (\A sr : WCSeg(sr) => WLsKeep(sr.id))
    BY <1>0, <1>1, <2>15, <2>17, <2>18, WQuietGlobal DEF WGDom, WInv
  <2>20 ValidEntriesType(WPre(auxCommitted, WsRep.lastSeq)) BY <1>0, WPreType DEF WGAux
  <2>21 TypeOK' BY <1>0, <1>1, <2>15, <2>10, <2>20 DEF TypeOK, WGDom
  <2>22 WMOK(rManifest[r])' BY <1>1, <2>15, <2>19, WMOKKeep
  <2>23 WRInv(r)'
    BY <1>0, <1>1, <1>2, <1>4, <2>9, <2>10, <2>15, <2>16, <2>22
    DEF WRInv, WPendSt, WWSt, WAllSt, TypeOK, WGDom
  <2> QED BY <2>19, <2>21, <2>23 DEF WInv
<1> QED BY <1>7, <1>8, <1>9

LEMMA WActWriteCheckpoint ==
  ASSUME WInv, NEW r \in Replicas, WriteCheckpoint(r)
  PROVE  WInv'
<1> USE WLabelsDistinct
<1>0 /\ TypeOK /\ WGKeys /\ WGLS /\ WGCP /\ WGAux /\ WGDom /\ WMOK(manifest)
     /\ \A q \in Replicas : WRInv(q)
  BY DEF WInv
<1>a WRInv(r) BY <1>0
<1>1 /\ rState[r] = READY
     /\ rManifest[r].version = manifest.version
     /\ UNCHANGED <<manifest, logSegments, auxUsedValues, auxCommitted, rAppliedSeq, rBurned,
                    rCandidateSeq, rManifest, rPendingSegment, rPendingValue, rMachineData>>
  BY DEF WriteCheckpoint
<1>2 PICK seq \in DOMAIN rMachineData[r] :
        /\ ValidCheckpointSeq(r, seq)
        /\ checkpoints' = checkpoints @@ ([seq |-> seq, attemptKey |-> auxAttemptKey] :>
                              [seq |-> seq, entries |-> CheckpointEntries(r, seq)])
        /\ rPendingCp' = [rPendingCp EXCEPT ![r] = [id |-> [seq |-> seq, attemptKey |-> auxAttemptKey], seq |-> seq]]
        /\ rState' = [rState EXCEPT ![r] = COMMIT_CHECKPOINT]
        /\ rOperation' = [rOperation EXCEPT ![r] = CHECKPOINT]
        /\ auxAttemptKey' = auxAttemptKey + 1
  BY DEF WriteCheckpoint
<1>k PICK k : k = auxAttemptKey OBVIOUS
<1> DEFINE WcpId == [seq |-> seq, attemptKey |-> k]
           WcpRef == [id |-> WcpId, seq |-> seq]
           WcpVal == [seq |-> seq, entries |-> CheckpointEntries(r, seq)]
           WMw == rManifest[r]
           WAw == rAppliedSeq[r]
<1>2b /\ auxAttemptKey' = k + 1
      /\ rPendingCp' = [rPendingCp EXCEPT ![r] = WcpRef]
      /\ rState' = [rState EXCEPT ![r] = COMMIT_CHECKPOINT]
      /\ rOperation' = [rOperation EXCEPT ![r] = CHECKPOINT]
      /\ ValidCheckpointSeq(r, seq)
  BY <1>2, <1>k
<1>3 /\ WMOK(WMw) /\ WAw = WMw.headSeq /\ WAw <= manifest.headSeq
     /\ rMachineData[r] = WPre(auxCommitted, WAw)
     /\ rPendingSegment[r] = None /\ rBurned[r] = <<>>
  BY <1>1, <1>a DEF WRInv, WPendSt
<1>4 /\ auxAttemptKey \in Nat /\ k \in Nat /\ WAw \in Nat /\ DOMAIN auxCommitted \subseteq Nat
     /\ auxCommitted \in [DOMAIN auxCommitted -> Values]
  BY <1>0, <1>k DEF TypeOK, WGAux
<1>5 seq \in DOMAIN auxCommitted /\ seq <= WAw /\ seq \in Nat
  BY <1>2, <1>3, <1>4 DEF WPre
<1>6 WcpId \notin DOMAIN checkpoints
  BY <1>0, <1>k DEF WGCP
<1>7 /\ DOMAIN checkpoints' = DOMAIN checkpoints \cup {WcpId}
     /\ checkpoints'[WcpId] = WcpVal
     /\ \A id \in DOMAIN checkpoints : checkpoints'[id] = checkpoints[id]
  BY <1>2, <1>6, <1>k
<1>8 CheckpointEntries(r, seq) = WPre(auxCommitted, seq)
  <2>1 {s \in DOMAIN rMachineData[r] : s <= seq} = {j \in DOMAIN auxCommitted : j <= seq}
    BY <1>3, <1>4, <1>5 DEF WPre
  <2> QED BY <2>1, <1>3 DEF CheckpointEntries, WPre
<1>9 WCpExt BY <1>7 DEF WCpExt
<1>10 WPendView BY <1>1, <1>2b, <1>0 DEF WPendView, TypeOK, WPendSt, WPKey
<1>11 \A sr : WCSeg(sr) => WLsKeep(sr.id) BY <1>1 DEF WLsKeep, WCSeg
<1>12 \A q \in Replicas : q # r => WLocalSame(q)
  BY <1>0, <1>1, <1>2b DEF WLocalSame, TypeOK
\* Global parts
<1>13 WGKeys' BY <1>0, <1>1, <1>2b DEF WGKeys, WPKey, TypeOK, WPendSt
<1>14 WGLS' BY <1>0, <1>1, <1>2b, <1>4, <1>k DEF WGLS
<1>15 WGCP'
  <2>1 ValidEntriesType(WPre(auxCommitted, seq)) BY <1>4, WPreType
  <2>2 \A id \in DOMAIN checkpoints :
          /\ id.attemptKey < auxAttemptKey'
          /\ checkpoints'[id].seq \in Nat
          /\ ValidEntriesType(checkpoints'[id].entries)
    BY <1>0, <1>2b, <1>4, <1>7, <1>k DEF WGCP, TypeOK, CheckpointIdType
  <2>3 /\ WcpId.attemptKey < auxAttemptKey'
       /\ checkpoints'[WcpId].seq \in Nat
       /\ ValidEntriesType(checkpoints'[WcpId].entries)
    BY <1>2b, <1>4, <1>5, <1>7, <1>8, <2>1
  <2> QED BY <1>7, <2>2, <2>3 DEF WGCP
<1>16 WGAux' BY <1>0, <1>1 DEF WGAux
<1>17 WGDom' BY <1>0, <1>1 DEF WGDom
<1>18 WMOK(manifest)'
  <2>1 PICK MM : MM = manifest OBVIOUS
  <2>2 WMOK(MM)' BY <1>0, <1>1, <1>9, <1>10, <1>11, <2>1, WMOKFrame
  <2> QED BY <2>1, <2>2, <1>1
<1>19 \A q \in Replicas : q # r => WRInv(q)'
  <2> SUFFICES ASSUME NEW q \in Replicas, q # r PROVE WRInv(q)' OBVIOUS
  <2>1 rState[q] = CAS_MANIFEST /\ rAppliedSeq[q] = manifest.headSeq => WLsKeep(WPRef(q).id)
    BY <1>0, <1>1 DEF WRInv, WPresent, WLsKeep
  <2>2 auxAttemptKey' \in Nat /\ auxAttemptKey <= auxAttemptKey' BY <1>2b, <1>4, <1>k
  <2> QED BY <1>0, <1>1, <1>9, <1>10, <1>11, <1>12, <2>1, <2>2, WOtherFrame
<1>20 TypeOK'
  <2>1 WcpId \in CheckpointIdType /\ WcpRef \in CheckpointRefType
    BY <1>4, <1>5 DEF CheckpointIdType, CheckpointRefType
  <2>2 ValidCheckpointType(WcpVal)
    BY <1>5, <1>8, <1>4, WPreType DEF ValidCheckpointType
  <2> QED BY <1>0, <1>1, <1>2b, <1>4, <1>7, <2>1, <2>2 DEF TypeOK
<1>21 WRInv(r)'
  <2>1 WCPOK(WcpRef)'
    <3>1 WcpRef \in CheckpointRefType BY <1>4, <1>5 DEF CheckpointIdType, CheckpointRefType
    <3>2 WcpId \in DOMAIN checkpoints' BY <1>7
    <3>3 checkpoints'[WcpId].seq = seq /\ checkpoints'[WcpId].entries = WPre(auxCommitted, seq)
      BY <1>7, <1>8
    <3>4 seq \in DOMAIN auxCommitted' BY <1>1, <1>5
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <1>1 DEF WCPOK
  <2>2 WCP(WMw) < seq /\ \E sr \in WMw.logSegments : sr.lastSeq = seq
    BY <1>2b, <1>5 DEF ValidCheckpointSeq, WCP
  <2>3 WMOK(WMw)' BY <1>0, <1>1, <1>9, <1>10, <1>11, WMOKKeep DEF WInv
  <2>4 rPendingCp'[r] = WcpRef BY <1>0, <1>2b DEF TypeOK
  <2>5 WCPOK(rPendingCp[r])' BY <2>1, <2>4
  <2> QED BY <1>0, <1>1, <1>2b, <1>3, <1>a, <2>2, <2>3, <2>4, <2>5
          DEF WRInv, WPendSt, WWSt, WAllSt, TypeOK
<1> QED BY <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, <1>19, <1>20, <1>21 DEF WInv

LEMMA WActClaimFreeLogSlot ==
  ASSUME WInv, NEW r \in Replicas, ClaimFreeLogSlot(r)
  PROVE  WInv'
<1> USE WLabelsDistinct
<1>0 /\ TypeOK /\ WGKeys /\ WGLS /\ WGCP /\ WGAux /\ WGDom /\ WMOK(manifest)
     /\ \A q \in Replicas : WRInv(q)
  BY DEF WInv
<1>a WRInv(r) BY <1>0
<1>1 /\ rState[r] = CLAIM_SLOT
     /\ UNCHANGED <<manifest, checkpoints, auxCommitted, auxUsedValues,
                   rOperation, rAppliedSeq, rManifest, rPendingValue,
                   rMachineData, rPendingCp, rBurned, rCandidateSeq>>
  BY DEF ClaimFreeLogSlot
<1>k PICK k : k = auxAttemptKey OBVIOUS
<1> DEFINE WcF == rCandidateSeq[r]
           WcL == rCandidateSeq[r] + Len(rPendingValue[r]) - 1
           WcRef == [id |-> WcF, firstSeq |-> WcF, lastSeq |-> WcL]
           WcSeg == [entries |-> Entries(r, WcF, WcL), attemptKey |-> k]
           WcPend == [ref |-> WcRef, segment |-> WcSeg]
<1>2 \/ /\ WcF \in DOMAIN logSegments
        /\ rState' = [rState EXCEPT ![r] = CHECK_SLOT]
        /\ UNCHANGED <<logSegments, rPendingSegment, auxAttemptKey>>
     \/ /\ WcF \notin DOMAIN logSegments
        /\ logSegments' = logSegments @@ (WcF :> WcSeg)
        /\ rPendingSegment' = [rPendingSegment EXCEPT ![r] = WcPend]
        /\ auxAttemptKey' = k + 1
        /\ rState' = [rState EXCEPT ![r] = CAS_MANIFEST]
  BY <1>k DEF ClaimFreeLogSlot
<1>b /\ rAppliedSeq[r] = rManifest[r].headSeq
     /\ rAppliedSeq[r] < rCandidateSeq[r]
     /\ rAppliedSeq[r] <= manifest.headSeq
     /\ WBurnOK(r)
     /\ rOperation[r] = WRITE
     /\ rPendingValue[r] \in Seq(Values) /\ Len(rPendingValue[r]) >= 1
     /\ rPendingSegment[r] = None
  BY <1>1, <1>a DEF WRInv, WWSt, WPendSt
<1>c rAppliedSeq[r] \in Nat /\ rCandidateSeq[r] \in Nat /\ manifest.headSeq \in Nat /\ k \in Nat
  BY <1>0, <1>k DEF TypeOK, ManifestType
<1>d CASE WcF \in DOMAIN logSegments
  <2>1 /\ rState' = [rState EXCEPT ![r] = CHECK_SLOT]
       /\ UNCHANGED <<logSegments, rPendingSegment, auxAttemptKey>>
    BY <1>2, <1>d
  <2>2 \A q \in Replicas : q # r => WLocalSame(q)
    BY <1>0, <1>1, <2>1 DEF WLocalSame, TypeOK
  <2>3 \A q \in Replicas : rState'[q] \in WPendSt <=> rState[q] \in WPendSt
    BY <1>0, <1>1, <2>1 DEF TypeOK, WPendSt
  <2>4 /\ WGKeys' /\ WGLS' /\ WGCP' /\ WGAux' /\ WGDom' /\ WMOK(manifest)'
       /\ \A q \in Replicas : q # r => WRInv(q)'
       /\ WPendView /\ WCpExt /\ (\A sr : WCSeg(sr) => WLsKeep(sr.id))
    BY <1>0, <1>1, <2>1, <2>2, <2>3, WQuietGlobal DEF WGDom, WInv
  <2>5 TypeOK' BY <1>0, <1>1, <2>1 DEF TypeOK
  <2>6 WMOK(rManifest[r])' BY <1>0, <1>1, <2>4, WMOKKeep DEF WInv
  <2>7 WRInv(r)'
    BY <1>0, <1>1, <1>a, <1>b, <2>1, <2>6 DEF WRInv, WPendSt, WWSt, WAllSt, TypeOK, WBurnOK
  <2> QED BY <2>4, <2>5, <2>7 DEF WInv
<1>e CASE WcF \notin DOMAIN logSegments
  <2>1 /\ logSegments' = logSegments @@ (WcF :> WcSeg)
       /\ rPendingSegment' = [rPendingSegment EXCEPT ![r] = WcPend]
       /\ auxAttemptKey' = k + 1
       /\ rState' = [rState EXCEPT ![r] = CAS_MANIFEST]
    BY <1>2, <1>e
  <2>2 /\ DOMAIN logSegments' = DOMAIN logSegments \cup {WcF}
       /\ logSegments'[WcF] = WcSeg
       /\ \A id \in DOMAIN logSegments : logSegments'[id] = logSegments[id]
    BY <2>1, <1>e
  <2>3 WcL \in Nat /\ WcF <= WcL
    BY <1>b, <1>c
  <2>4 Entries(r, WcF, WcL) \in [WcF..WcL -> Values]
    <3>1 \A i \in WcF..WcL : i - (WcF - 1) \in 1..Len(rPendingValue[r])
      BY <1>b, <1>c, <2>3
    <3>2 \A i \in 1..Len(rPendingValue[r]) : rPendingValue[r][i] \in Values
      BY <1>b
    <3> QED BY <3>1, <3>2 DEF Entries
  <2>5 ValidEntriesType(Entries(r, WcF, WcL))
    BY <2>4, <1>c DEF ValidEntriesType
  <2>6 /\ rPendingSegment'[r] = WcPend
       /\ \A q \in Replicas : q # r => rPendingSegment'[q] = rPendingSegment[q]
    BY <2>1, <1>0 DEF WGDom
  <2>7 \A q \in Replicas : q # r => WLocalSame(q)
    BY <1>0, <1>1, <2>1, <2>6 DEF WLocalSame, TypeOK
  <2>8 WPendView
    BY <1>0, <1>1, <2>1, <2>6, <1>k DEF WPendView, TypeOK, WPKey
  <2>9 WCpExt BY <1>1 DEF WCpExt
  <2>10 \A sr : WCSeg(sr) => WLsKeep(sr.id)
    BY <2>2 DEF WCSeg, WLsKeep
  <2>11 TypeOK'
    <3>1 ValidLogSegmentType(WcSeg) BY <2>5, <1>c DEF ValidLogSegmentType
    <3>2 ValidPendingSegment(WcPend) BY <3>1, <2>3, <1>c DEF ValidPendingSegment, LogSegmentRefType
    <3>3 \A id \in DOMAIN logSegments' : id \in Nat /\ ValidLogSegmentType(logSegments'[id])
      BY <2>2, <3>1, <1>0, <1>c DEF TypeOK
    <3>4 \A q \in Replicas : ValidPendingSegment(rPendingSegment'[q])
      BY <2>6, <3>2, <1>0 DEF TypeOK
    <3>5 rState' \in [Replicas -> {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT,
                                CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT,
                                DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT,
                                ILLEGAL_STATE}]
      BY <2>1, <1>0 DEF TypeOK
    <3>6 auxAttemptKey' \in Nat BY <2>1, <1>c
    <3> QED BY <1>0, <1>1, <3>3, <3>4, <3>5, <3>6 DEF TypeOK
  <2>12 WGKeys'
    <3>1 WPKey(r)' = k BY <2>6 DEF WPKey
    <3>2 \A q \in Replicas : q # r /\ rState'[q] \in WPendSt =>
            rState[q] \in WPendSt /\ WPKey(q)' = WPKey(q) /\ WPKey(q) < k
      BY <2>1, <2>6, <1>0, <1>k DEF WRInv, WPendOK, TypeOK, WPKey
    <3>3 \A q \in Replicas : q # r /\ rState'[q] \in WPendSt => WPKey(q)' # k
      BY <3>2, <1>c
    <3> QED BY <3>1, <3>2, <3>3, <1>0 DEF WGKeys
  <2>13 WGLS'
    <3>1 \A id \in DOMAIN logSegments :
            logSegments'[id].attemptKey \in Nat /\ logSegments'[id].attemptKey < auxAttemptKey'
            /\ ValidEntriesType(logSegments'[id].entries)
      BY <1>0, <2>1, <2>2, <1>c, <1>k DEF WGLS
    <3>2 logSegments'[WcF].attemptKey \in Nat /\ logSegments'[WcF].attemptKey < auxAttemptKey'
         /\ ValidEntriesType(logSegments'[WcF].entries)
      BY <2>1, <2>2, <2>5, <1>c
    <3> QED BY <3>1, <3>2, <2>2 DEF WGLS
  <2>14 WGCP'
    <3>1 checkpoints' = checkpoints BY <1>1
    <3>2 \A id \in DOMAIN checkpoints : id.attemptKey \in Nat BY <1>0 DEF TypeOK, CheckpointIdType
    <3>3 auxAttemptKey' = auxAttemptKey + 1 /\ auxAttemptKey \in Nat BY <2>1, <1>k, <1>c
    <3> QED BY <1>0, <3>1, <3>2, <3>3 DEF WGCP
  <2>15 WGAux' BY <1>0, <1>1 DEF WGAux
  <2>16 WGDom' BY <1>0, <1>1, <2>1 DEF WGDom
  <2>17 WMOK(manifest)'
    <3>1 PICK MM : MM = manifest OBVIOUS
    <3>2 WMOK(MM)' BY <1>0, <1>1, <2>8, <2>9, <2>10, <3>1, WMOKFrame
    <3> QED BY <3>1, <3>2, <1>1
  <2>18 \A q \in Replicas : q # r => WRInv(q)'
    <3> SUFFICES ASSUME NEW q \in Replicas, q # r PROVE WRInv(q)' OBVIOUS
    <3>1 rState[q] = CAS_MANIFEST /\ rAppliedSeq[q] = manifest.headSeq => WLsKeep(WPRef(q).id)
      BY <1>0, <2>2 DEF WRInv, WPresent, WLsKeep
    <3>2 auxAttemptKey' \in Nat /\ auxAttemptKey <= auxAttemptKey' BY <2>1, <1>c, <1>k
    <3> QED BY <1>0, <1>1, <2>7, <2>8, <2>9, <2>10, <3>1, <3>2, WOtherFrame
  <2>19 WRInv(r)'
    <3>1 WMOK(rManifest[r])' BY <1>0, <1>1, <2>8, <2>9, <2>10, WMOKKeep DEF WInv
    <3>2 WPendOK(r)'
      <4>1 rPendingSegment'[r].ref = WcRef /\ rPendingSegment'[r].segment = WcSeg BY <2>6
      <4>2 WcRef \in LogSegmentRefType BY <2>3, <1>c DEF LogSegmentRefType
      <4>3 rAppliedSeq'[r] < WcF BY <1>1, <1>b
      <4>4 auxAttemptKey' = k + 1 /\ k \in Nat BY <2>1, <1>c
      <4>5 WcSeg.entries \in [WcRef.firstSeq..WcRef.lastSeq -> Values] BY <2>4
      <4> QED BY <4>1, <4>2, <4>3, <4>4, <4>5, <2>3 DEF WPendOK, WPRef, WPKey
    <3>3 WPresent(r)'
      BY <2>2, <2>6 DEF WPresent, WPRef
    <3>4 rState'[r] = CAS_MANIFEST BY <2>1, <1>0 DEF TypeOK
    <3> QED BY <1>0, <1>1, <1>a, <1>b, <2>6, <3>1, <3>2, <3>3, <3>4
            DEF WRInv, WPendSt, WWSt, WAllSt, TypeOK, WBurnOK, WPRef
  <2> QED BY <2>11, <2>12, <2>13, <2>14, <2>15, <2>16, <2>17, <2>18, <2>19 DEF WInv
<1> QED BY <1>d, <1>e

LEMMA WCasFail ==
  ASSUME WInv, NEW r \in Replicas, rState[r] = CAS_MANIFEST,
         rAppliedSeq[r] < manifest.headSeq,
         rManifest' = [rManifest EXCEPT ![r] = manifest],
         rState' = [rState EXCEPT ![r] = DELETE_OWN_SEGMENT],
         UNCHANGED <<logSegments, checkpoints, auxAttemptKey, auxUsedValues, rBurned,
                     rCandidateSeq, rPendingCp, manifest, auxCommitted, rOperation,
                     rMachineData, rAppliedSeq, rPendingValue, rPendingSegment>>
  PROVE  WInv'
<1> USE WLabelsDistinct
<1>0 /\ TypeOK /\ WGKeys /\ WGLS /\ WGCP /\ WGAux /\ WGDom /\ WMOK(manifest)
     /\ \A q \in Replicas : WRInv(q)
  BY DEF WInv
<1>a WRInv(r) BY <1>0
<1>2 \A q \in Replicas : q # r => WLocalSame(q)
  BY <1>0 DEF WLocalSame, TypeOK
<1>3 \A q \in Replicas : rState'[q] \in WPendSt <=> rState[q] \in WPendSt
  BY <1>0 DEF TypeOK, WPendSt
<1>4 /\ WGKeys' /\ WGLS' /\ WGCP' /\ WGAux' /\ WGDom' /\ WMOK(manifest)'
     /\ \A q \in Replicas : q # r => WRInv(q)'
     /\ WPendView /\ WCpExt /\ (\A sr : WCSeg(sr) => WLsKeep(sr.id))
  BY <1>0, <1>2, <1>3, WQuietGlobal DEF WGDom, WInv
<1>5 TypeOK' BY <1>0 DEF TypeOK
<1>6 WRInv(r)'
  <2>1 rManifest'[r] = manifest /\ rState'[r] = DELETE_OWN_SEGMENT BY <1>0 DEF TypeOK
  <2>2 WMOK(rManifest[r])' BY <1>4, <2>1
  <2>3 WPendOK(r)' BY <1>a DEF WRInv, WPendSt, WPendOK, WPRef, WPKey
  <2> QED BY <1>0, <1>a, <2>1, <2>2, <2>3 DEF WRInv, WPendSt, WWSt, WAllSt, TypeOK
<1> QED BY <1>4, <1>5, <1>6 DEF WInv

LEMMA WCasRefresh ==
  ASSUME WInv, NEW r \in Replicas, rState[r] = CAS_MANIFEST,
         rAppliedSeq[r] = manifest.headSeq,
         rManifest' = [rManifest EXCEPT ![r] = manifest],
         UNCHANGED <<logSegments, checkpoints, auxAttemptKey, auxUsedValues, rBurned,
                     rCandidateSeq, rPendingCp, manifest, auxCommitted, rOperation, rState,
                     rMachineData, rAppliedSeq, rPendingValue, rPendingSegment>>
  PROVE  WInv'
<1> USE WLabelsDistinct
<1>0 /\ TypeOK /\ WGKeys /\ WGLS /\ WGCP /\ WGAux /\ WGDom /\ WMOK(manifest)
     /\ \A q \in Replicas : WRInv(q)
  BY DEF WInv
<1>a WRInv(r) BY <1>0
<1>2 \A q \in Replicas : q # r => WLocalSame(q)
  BY <1>0 DEF WLocalSame, TypeOK
<1>3 \A q \in Replicas : rState'[q] \in WPendSt <=> rState[q] \in WPendSt
  BY <1>0 DEF TypeOK, WPendSt
<1>4 /\ WGKeys' /\ WGLS' /\ WGCP' /\ WGAux' /\ WGDom' /\ WMOK(manifest)'
     /\ \A q \in Replicas : q # r => WRInv(q)'
     /\ WPendView /\ WCpExt /\ (\A sr : WCSeg(sr) => WLsKeep(sr.id))
  BY <1>0, <1>2, <1>3, WQuietGlobal DEF WGDom, WInv
<1>5 TypeOK' BY <1>0 DEF TypeOK
<1>6 WRInv(r)'
  <2>1 rManifest'[r] = manifest BY <1>0 DEF TypeOK
  <2>2 WMOK(rManifest[r])' BY <1>4, <2>1
  <2>3 WPendOK(r)' BY <1>a DEF WRInv, WPendSt, WPendOK, WPRef, WPKey
  <2>4 WPresent(r)' BY <1>a DEF WRInv, WPresent, WPRef
  <2> QED BY <1>0, <1>a, <2>1, <2>2, <2>3, <2>4 DEF WRInv, WPendSt, WWSt, WAllSt, TypeOK, WBurnOK, WPRef
<1> QED BY <1>4, <1>5, <1>6 DEF WInv

LEMMA WCasSucc ==
  ASSUME WInv, NEW r \in Replicas, CasManifest(r),
         rManifest[r].version = manifest.version
  PROVE  WInv'
<1> USE WLabelsDistinct
<1>q PICK sRef : sRef = rPendingSegment[r].ref OBVIOUS
<1>e PICK E : E = rPendingSegment[r].segment.entries OBVIOUS
<1> DEFINE WsF == sRef.firstSeq
           WsL == sRef.lastSeq
           WmH == manifest.headSeq
<1>p PICK S : S = [rManifest[r] EXCEPT !.headSeq = sRef.lastSeq,
                                       !.logSegments = @ \union {sRef},
                                       !.version = @ + 1]
  OBVIOUS
<1>0 /\ TypeOK /\ WGKeys /\ WGLS /\ WGCP /\ WGAux /\ WGDom /\ WMOK(manifest)
     /\ \A q \in Replicas : WRInv(q)
  BY DEF WInv
<1>a WRInv(r) BY <1>0
<1>A /\ rState[r] = CAS_MANIFEST
     /\ manifest' = S
     /\ rManifest' = [rManifest EXCEPT ![r] = S]
     /\ rMachineData' = [rMachineData EXCEPT ![r] = ConcatEntries(rMachineData[r], E)]
     /\ rAppliedSeq' = [rAppliedSeq EXCEPT ![r] = WsL]
     /\ rPendingValue' = [rPendingValue EXCEPT ![r] = None]
     /\ rPendingSegment' = [rPendingSegment EXCEPT ![r] = None]
     /\ auxCommitted' = ConcatEntries(auxCommitted, E)
     /\ \/ /\ Len(rBurned[r]) = 0
           /\ rState' = [rState EXCEPT ![r] = READY]
           /\ rOperation' = [rOperation EXCEPT ![r] = READY]
        \/ /\ Len(rBurned[r]) # 0
           /\ rState' = [rState EXCEPT ![r] = DELETE_BURNED_SEGMENTS]
           /\ rOperation' = rOperation
     /\ UNCHANGED <<logSegments, checkpoints, auxAttemptKey, auxUsedValues,
                    rBurned, rCandidateSeq, rPendingCp>>
  BY <1>p, <1>q, <1>e DEF CasManifest, TransitionToReady
\* Facts about r before the step
<1>1 rManifest[r] = manifest
  <2>1 WMOK(rManifest[r]) BY <1>a, <1>A DEF WRInv
  <2> QED BY <2>1 DEF WMOK, WMRel
<1>2 /\ rAppliedSeq[r] = WmH
     /\ rMachineData[r] = WPre(auxCommitted, WmH)
     /\ WPendOK(r) /\ WPresent(r) /\ WBurnOK(r)
     /\ rAppliedSeq[r] < rCandidateSeq[r]
     /\ WsF = rCandidateSeq[r]
     /\ rOperation[r] = WRITE
  BY <1>1, <1>a, <1>A, <1>q DEF WRInv, WPendSt, WWSt, WPRef
<1>3 /\ sRef \in LogSegmentRefType /\ sRef.id = WsF /\ WsF <= WsL
     /\ E \in [WsF..WsL -> Values]
     /\ WPKey(r) \in Nat /\ WPKey(r) < auxAttemptKey
     /\ WmH < WsF
     /\ sRef.id \in DOMAIN logSegments /\ logSegments[sRef.id] = rPendingSegment[r].segment
  BY <1>2, <1>q, <1>e DEF WPendOK, WPresent, WPRef, WPKey
<1>4 /\ WsF \in Nat /\ WsL \in Nat /\ WmH \in Nat
     /\ manifest \in ManifestType
     /\ DOMAIN auxCommitted \subseteq 1..WmH
     /\ auxCommitted \in [DOMAIN auxCommitted -> Values]
     /\ (WmH = 0 \/ WmH \in DOMAIN auxCommitted)
     /\ auxAttemptKey \in Nat
  BY <1>0, <1>3 DEF TypeOK, WGAux, LogSegmentRefType, ManifestType
\* The successor manifest
<1>s /\ S.headSeq = WsL
     /\ S.logSegments = manifest.logSegments \cup {sRef}
     /\ S.checkpoint = manifest.checkpoint
     /\ S.version = manifest.version + 1
     /\ S \in ManifestType
     /\ WCP(S) = WCP(manifest)
  <2>1 S = [manifest EXCEPT !.headSeq = WsL,
                            !.logSegments = manifest.logSegments \cup {sRef},
                            !.version = manifest.version + 1]
    BY <1>1, <1>p
  <2>2 /\ S.headSeq = WsL
       /\ S.logSegments = manifest.logSegments \cup {sRef}
       /\ S.checkpoint = manifest.checkpoint
       /\ S.version = manifest.version + 1
    BY <2>1, <1>4 DEF ManifestType
  <2>3 S \in ManifestType BY <2>1, <1>3, <1>4 DEF ManifestType
  <2>4 WCP(S) = WCP(manifest) BY <2>2 DEF WCP
  <2> QED BY <2>2, <2>3, <2>4
\* The new committed log
<1>5 auxCommitted' = [x \in DOMAIN auxCommitted \cup (WsF..WsL) |->
                        IF x \in DOMAIN auxCommitted THEN auxCommitted[x] ELSE E[x]]
  <2>1 DOMAIN E = WsF..WsL BY <1>3
  <2>2 \A i \in DOMAIN auxCommitted : i \notin WsF..WsL BY <1>3, <1>4
  <2>3 ConcatEntries(auxCommitted, E) = auxCommitted @@ E
    BY <2>1, <2>2 DEF ConcatEntries
  <2>4 auxCommitted @@ E = [x \in DOMAIN auxCommitted \cup DOMAIN E |->
                             IF x \in DOMAIN auxCommitted THEN auxCommitted[x] ELSE E[x]]
    OBVIOUS
  <2> QED BY <1>A, <2>1, <2>3, <2>4
<1>6 /\ DOMAIN auxCommitted' = DOMAIN auxCommitted \cup (WsF..WsL)
     /\ \A j \in DOMAIN auxCommitted : auxCommitted'[j] = auxCommitted[j]
     /\ \A j \in WsF..WsL : auxCommitted'[j] = E[j]
  BY <1>5, <1>3, <1>4
<1>7 /\ auxCommitted' \in [DOMAIN auxCommitted' -> Values]
     /\ DOMAIN auxCommitted' \subseteq 1..WsL
     /\ DOMAIN auxCommitted' \subseteq Nat
     /\ WsL \in DOMAIN auxCommitted'
  BY <1>3, <1>4, <1>5, <1>6
<1>8 WAuxExt BY <1>3, <1>4, <1>6 DEF WAuxExt
<1>9 WSegE(auxCommitted', WsF, WsL) = E
  BY <1>3, <1>6 DEF WSegE
<1>10 rMachineData'[r] = WPre(auxCommitted', WsL)
  <2>1 /\ DOMAIN auxCommitted \subseteq DOMAIN auxCommitted'
       /\ \A j \in DOMAIN auxCommitted : auxCommitted'[j] = auxCommitted[j]
       /\ \A j \in DOMAIN auxCommitted' : j \notin DOMAIN auxCommitted => WmH < j
    BY <1>8 DEF WAuxExt
  <2>2 WPre(auxCommitted', WmH) = WPre(auxCommitted, WmH)
    BY <1>4, <1>7, <2>1, WPreFrame
  <2>3 \A j \in DOMAIN auxCommitted' : WmH < j /\ j <= WsL => WsF <= j
    BY <1>4, <1>6
  <2>4 (WsF..WsL) \subseteq DOMAIN auxCommitted' BY <1>6
  <2>5 ConcatEntries(WPre(auxCommitted', WmH), WSegE(auxCommitted', WsF, WsL)) = WPre(auxCommitted', WsL)
    BY <1>3, <1>4, <1>7, <2>3, <2>4, WConcatPre
  <2>6 rMachineData'[r] = ConcatEntries(WPre(auxCommitted, WmH), E)
    BY <1>0, <1>2, <1>A DEF WGDom
  <2> QED BY <2>2, <1>9, <2>5, <2>6
\* Frame facts
<1>r /\ rState'[r] \in {READY, DELETE_BURNED_SEGMENTS}
     /\ rState'[r] \notin WPendSt
     /\ \A q \in Replicas : q # r => rState'[q] = rState[q] /\ rPendingSegment'[q] = rPendingSegment[q]
  <2>1 rState'[r] \in {READY, DELETE_BURNED_SEGMENTS} BY <1>0, <1>A DEF TypeOK
  <2>2 rState'[r] \notin WPendSt BY <2>1 DEF WPendSt
  <2>3 \A q \in Replicas : q # r => rState'[q] = rState[q] BY <1>0, <1>A DEF TypeOK
  <2>4 \A q \in Replicas : q # r => rPendingSegment'[q] = rPendingSegment[q] BY <1>0, <1>A DEF WGDom
  <2> QED BY <2>1, <2>2, <2>3, <2>4
<1>11 WPendView BY <1>r DEF WPendView, WPKey
<1>12 WCpExt BY <1>A DEF WCpExt
<1>13 \A sr : WCSeg(sr) => WLsKeep(sr.id) BY <1>A DEF WLsKeep, WCSeg
<1>14 \A q \in Replicas : q # r => WLocalSame(q)
  BY <1>0, <1>A, <1>r DEF WLocalSame, TypeOK, WGDom
\* The new manifest is well formed
<1>15 WMStruct(S)
  <2>1 WCP(manifest) <= WmH /\ WCP(manifest) \in Nat BY <1>0, <1>4, WCPNat DEF WMOK, WMStruct
  <2>2 \A s \in manifest.logSegments :
          /\ s.id = s.firstSeq /\ 1 <= s.firstSeq /\ s.firstSeq <= s.lastSeq
          /\ s.lastSeq <= WmH /\ WCP(manifest) < s.firstSeq
    BY <1>0 DEF WMOK, WMStruct
  <2>3 \A s1, s2 \in manifest.logSegments :
          s1 # s2 /\ s1.firstSeq <= s2.firstSeq => s1.lastSeq < s2.firstSeq
    BY <1>0 DEF WMOK, WMStruct
  <2>4 \A s \in manifest.logSegments : s.firstSeq \in Nat /\ s.lastSeq \in Nat
    BY <1>4 DEF ManifestType, LogSegmentRefType
  <2>5 WCP(S) <= S.headSeq BY <1>s, <2>1, <1>3, <1>4
  <2>6 \A s \in S.logSegments :
          /\ s.id = s.firstSeq /\ 1 <= s.firstSeq /\ s.firstSeq <= s.lastSeq
          /\ s.lastSeq <= S.headSeq /\ WCP(S) < s.firstSeq
    BY <1>s, <2>1, <2>2, <2>4, <1>3, <1>4
  <2>7 \A s1, s2 \in S.logSegments :
          s1 # s2 /\ s1.firstSeq <= s2.firstSeq => s1.lastSeq < s2.firstSeq
    <3> SUFFICES ASSUME NEW s1 \in S.logSegments, NEW s2 \in S.logSegments,
                        s1 # s2, s1.firstSeq <= s2.firstSeq
                 PROVE  s1.lastSeq < s2.firstSeq
      OBVIOUS
    <3>1 CASE s1 \in manifest.logSegments /\ s2 \in manifest.logSegments
      BY <3>1, <2>3
    <3>2 CASE s1 \in manifest.logSegments /\ s2 = sRef
      BY <3>2, <2>2, <2>4, <1>3, <1>4
    <3>3 CASE s1 = sRef /\ s2 \in manifest.logSegments
      BY <3>3, <2>2, <2>4, <1>3, <1>4
    <3>4 CASE s1 = sRef /\ s2 = sRef
      BY <3>4
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <1>s
  <2> QED BY <1>s, <2>5, <2>6, <2>7 DEF WMStruct
<1>16 WCSeg(sRef)'
  <2>1 logSegments'[sRef.id] = logSegments[sRef.id] /\ sRef.id \in DOMAIN logSegments'
    BY <1>3, <1>A
  <2>2 logSegments[sRef.id].entries = E /\ logSegments[sRef.id].attemptKey = WPKey(r)
    BY <1>3, <1>e DEF WPKey
  <2>3 sRef.id \in DOMAIN auxCommitted' /\ (sRef.firstSeq..sRef.lastSeq) \subseteq DOMAIN auxCommitted'
    BY <1>3, <1>4, <1>6
  <2>4 \A q \in Replicas : rState'[q] \in WPendSt => logSegments'[sRef.id].attemptKey # WPKey(q)'
    <3> SUFFICES ASSUME NEW q \in Replicas, rState'[q] \in WPendSt
                 PROVE  logSegments'[sRef.id].attemptKey # WPKey(q)'
      OBVIOUS
    <3>1 q # r BY <1>r
    <3>2 rState[q] \in WPendSt /\ WPKey(q)' = WPKey(q) BY <3>1, <1>r DEF WPKey
    <3>3 WPKey(q) # WPKey(r) BY <3>1, <3>2, <1>0, <1>A DEF WGKeys, WPendSt
    <3> QED BY <2>1, <2>2, <3>2, <3>3
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <1>9 DEF WCSeg
<1>17 WMStore(S)'
  <2>1 S.headSeq = 0 \/ S.headSeq \in DOMAIN auxCommitted' BY <1>s, <1>7
  <2>2 S.checkpoint # None => WCPOK(S.checkpoint)'
    <3> SUFFICES ASSUME S.checkpoint # None PROVE WCPOK(S.checkpoint)' OBVIOUS
    <3>0 PICK c : c = manifest.checkpoint OBVIOUS
    <3>1 WCPOK(c) BY <3>0, <1>0, <1>s DEF WMOK, WMStore
    <3>2 c.seq <= WmH
      <4>1 WCP(manifest) <= WmH BY <1>0 DEF WMOK, WMStruct
      <4> QED BY <4>1, <1>s, <3>0 DEF WCP
    <3>3 DOMAIN auxCommitted' \subseteq Int BY <1>7
    <3>4 WCPOK(c)' BY <3>1, <3>2, <3>3, <1>4, <1>8, <1>12, WCPOKFrame
    <3> QED BY <3>0, <3>4, <1>s
  <2>3 \A s \in S.logSegments : WCSeg(s)'
    <3> SUFFICES ASSUME NEW s \in S.logSegments PROVE WCSeg(s)' OBVIOUS
    <3>1 CASE s = sRef BY <3>1, <1>16
    <3>2 CASE s \in manifest.logSegments
      <4>1 WCSeg(s) BY <3>2, <1>0 DEF WMOK, WMStore
      <4>2 WLsKeep(s.id) BY <4>1, <1>13
      <4> QED BY <4>1, <4>2, <1>0, <1>4, <1>8, <1>11, WCSegFrame
    <3> QED BY <3>1, <3>2, <1>s
  <2>4 \A j \in DOMAIN auxCommitted' :
          WCP(S) < j /\ j <= S.headSeq =>
             \E s \in S.logSegments : s.firstSeq <= j /\ j <= s.lastSeq
    <3> SUFFICES ASSUME NEW j \in DOMAIN auxCommitted', WCP(S) < j, j <= S.headSeq
                 PROVE  \E s \in S.logSegments : s.firstSeq <= j /\ j <= s.lastSeq
      OBVIOUS
    <3>1 CASE j \in DOMAIN auxCommitted
      <4>1 j <= WmH BY <3>1, <1>4
      <4>2 \E s \in manifest.logSegments : s.firstSeq <= j /\ j <= s.lastSeq
        BY <3>1, <4>1, <1>s, <1>0 DEF WMOK, WMStore
      <4> QED BY <4>2, <1>s
    <3>2 CASE j \in WsF..WsL
      <4>1 sRef \in S.logSegments BY <1>s
      <4> QED BY <3>2, <4>1
    <3> QED BY <3>1, <3>2, <1>6
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF WMStore
<1>18 WMRel(S)'
  <2>1 WCP(S) \in Nat BY <1>s, WCPNat
  <2> QED BY <1>A, <1>s, <2>1 DEF WMRel, ManifestType
<1>19 WMOK(S)' BY <1>15, <1>17, <1>18 DEF WMOK
<1>20 WMOK(manifest)' BY <1>19, <1>A
\* Other replicas
<1>21 WMGrow
  <2>1 WCP(manifest) \in Nat BY <1>4, WCPNat
  <2> QED BY <1>A, <1>s, <1>3, <1>4, <2>1 DEF WMGrow, ManifestType
<1>22 \A q \in Replicas : q # r => WRInv(q)'
  <2> SUFFICES ASSUME NEW q \in Replicas, q # r PROVE WRInv(q)' OBVIOUS
  <2>1 rAppliedSeq[q] <= WmH /\ rAppliedSeq[q] \in Nat BY <1>0 DEF WRInv, TypeOK
  <2>2 rState[q] = CAS_MANIFEST /\ rAppliedSeq[q] = manifest'.headSeq =>
          rAppliedSeq[q] = manifest.headSeq /\ WLsKeep(WPRef(q).id)
    BY <2>1, <1>A, <1>s, <1>3, <1>4
  <2>3 auxAttemptKey' \in Nat /\ auxAttemptKey <= auxAttemptKey' BY <1>A, <1>4
  <2>4 DOMAIN auxCommitted' \subseteq Int BY <1>7
  <2>5 manifest' \in ManifestType BY <1>A, <1>s
  <2> QED BY <1>0, <1>8, <1>11, <1>12, <1>13, <1>14, <1>21, <2>2, <2>3, <2>4, <2>5, WOtherGrow
\* Global parts
<1>23 TypeOK'
  <2>1 ValidEntriesType(WPre(auxCommitted', WsL)) BY <1>7, WPreType
  <2>2 \A q \in Replicas : ValidEntriesType(rMachineData'[q])
    BY <2>1, <1>10, <1>0, <1>A DEF TypeOK, WGDom
  <2>3 \A q \in Replicas : ValidPendingSegment(rPendingSegment'[q])
    BY <1>0, <1>A DEF TypeOK, ValidPendingSegment, WGDom
  <2>4 ValidEntriesType(auxCommitted') BY <1>7 DEF ValidEntriesType
  <2>5 rOperation' \in [Replicas -> {IDLE, READY, REPLICATE, WRITE, CHECKPOINT}]
    BY <1>0, <1>A DEF TypeOK
  <2>6 rState' \in [Replicas -> {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT,
                                CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT,
                                DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT,
                                ILLEGAL_STATE}]
    BY <1>0, <1>A DEF TypeOK
  <2>7 rManifest' \in [Replicas -> ManifestType \union {None}] BY <1>0, <1>A, <1>s DEF TypeOK
  <2>8 rAppliedSeq' \in [Replicas -> Nat] /\ rPendingValue' \in [Replicas -> Seq(Values) \union {None}]
    BY <1>0, <1>A, <1>4 DEF TypeOK
  <2> QED BY <1>0, <1>A, <1>s, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8 DEF TypeOK
<1>24 WGKeys' BY <1>0, <1>r DEF WGKeys, WPKey
<1>25 WGLS' BY <1>0, <1>A DEF WGLS
<1>26 WGCP' BY <1>0, <1>A DEF WGCP
<1>27 WGAux' BY <1>7, <1>A, <1>s DEF WGAux
<1>28 WGDom' BY <1>0, <1>A DEF WGDom
\* The replica r itself
<1>29 WRInv(r)'
  <2>1 /\ rManifest'[r] = S /\ rAppliedSeq'[r] = WsL /\ rPendingSegment'[r] = None
       /\ rBurned'[r] = rBurned[r]
    BY <1>0, <1>A DEF TypeOK, WGDom
  <2>2 WMOK(rManifest[r])' BY <2>1, <1>19
  <2>3 WBnd(S, WsL) BY <1>s DEF WBnd
  <2>4 rBurned[r] \in Seq(BurnedType) BY <1>0 DEF TypeOK
  <2>5 rState'[r] = DELETE_BURNED_SEGMENTS => Len(rBurned[r]) >= 1 /\ WBurnDel(r)'
    <3> SUFFICES ASSUME rState'[r] = DELETE_BURNED_SEGMENTS
                 PROVE  Len(rBurned[r]) >= 1 /\ WBurnDel(r)'
      OBVIOUS
    <3>1 Len(rBurned[r]) # 0 BY <1>A, <1>0 DEF TypeOK
    <3>2 \A i \in 1..Len(rBurned[r]) :
            /\ WmH < rBurned[r][i].id /\ rBurned[r][i].id < WsF
            /\ rBurned[r][i].id \in Nat
      BY <1>2, <2>4 DEF WBurnOK, BurnedType
    <3>3 \A i \in 1..Len(rBurned[r]) :
            rBurned[r][i].id \notin DOMAIN auxCommitted' /\ rBurned[r][i].id < WsL
      BY <3>2, <1>3, <1>4, <1>6
    <3> QED BY <3>1, <3>3, <2>4, <1>A, <1>s DEF WBurnDel
  <2>6 rState'[r] = READY => rOperation'[r] = READY /\ rBurned[r] = <<>>
    <3> SUFFICES ASSUME rState'[r] = READY PROVE rOperation'[r] = READY /\ rBurned[r] = <<>>
      OBVIOUS
    <3>1 Len(rBurned[r]) = 0 /\ rOperation' = [rOperation EXCEPT ![r] = READY]
      BY <1>A, <1>0 DEF TypeOK
    <3> QED BY <3>1, <2>4, <1>0 DEF TypeOK
  <2>7 rState'[r] = DELETE_BURNED_SEGMENTS => rOperation'[r] = WRITE
    BY <1>A, <1>2, <1>0 DEF TypeOK
  <2> QED BY <1>r, <1>10, <1>s, <1>A, <1>4, <2>1, <2>2, <2>3, <2>5, <2>6, <2>7
          DEF WRInv, WPendSt, WWSt, WAllSt
<1> QED BY <1>20, <1>22, <1>23, <1>24, <1>25, <1>26, <1>27, <1>28, <1>29 DEF WInv

LEMMA WActCasManifest ==
  ASSUME WInv, NEW r \in Replicas, CasManifest(r)
  PROVE  WInv'
<1>1 rState[r] = CAS_MANIFEST BY DEF CasManifest
<1>2 CASE rManifest[r].version /= manifest.version /\ rAppliedSeq[r] < manifest.headSeq
  <2>1 /\ rManifest' = [rManifest EXCEPT ![r] = manifest]
       /\ rState' = [rState EXCEPT ![r] = DELETE_OWN_SEGMENT]
       /\ UNCHANGED <<logSegments, checkpoints, auxAttemptKey, auxUsedValues, rBurned,
                     rCandidateSeq, rPendingCp, manifest, auxCommitted, rOperation,
                     rMachineData, rAppliedSeq, rPendingValue, rPendingSegment>>
    BY <1>2 DEF CasManifest, RefreshManifest
  <2> QED BY <1>1, <1>2, <2>1, WCasFail
<1>3 CASE rManifest[r].version /= manifest.version /\ ~(rAppliedSeq[r] < manifest.headSeq)
  <2>1 /\ rAppliedSeq[r] = manifest.headSeq
       /\ rManifest' = [rManifest EXCEPT ![r] = manifest]
       /\ UNCHANGED <<logSegments, checkpoints, auxAttemptKey, auxUsedValues, rBurned,
                     rCandidateSeq, rPendingCp, manifest, auxCommitted, rOperation, rState,
                     rMachineData, rAppliedSeq, rPendingValue, rPendingSegment>>
    BY <1>3 DEF CasManifest, RefreshManifest
  <2> QED BY <1>1, <2>1, WCasRefresh
<1>4 CASE rManifest[r].version = manifest.version
  BY <1>4, WCasSucc
<1> QED BY <1>2, <1>3, <1>4

LEMMA WActDeleteOwn ==
  ASSUME WInv, NEW r \in Replicas, DeleteOwnLogSegment(r)
  PROVE  WInv'
<1> USE WLabelsDistinct
<1>0 /\ TypeOK /\ WGKeys /\ WGLS /\ WGCP /\ WGAux /\ WGDom /\ WMOK(manifest)
     /\ \A q \in Replicas : WRInv(q)
  BY DEF WInv
<1>a WRInv(r) BY <1>0
<1>q PICK id0 : id0 = rPendingSegment[r].ref.id OBVIOUS
<1>k PICK key0 : key0 = rPendingSegment[r].segment.attemptKey OBVIOUS
<1>1 /\ rState[r] = DELETE_OWN_SEGMENT
     /\ logSegments' = IF id0 \in DOMAIN logSegments /\ logSegments[id0].attemptKey = key0
                       THEN RemoveKey(logSegments, id0) ELSE logSegments
     /\ rPendingSegment' = [rPendingSegment EXCEPT ![r] = None]
     /\ rCandidateSeq' = [rCandidateSeq EXCEPT ![r] = rManifest[r].headSeq + 1]
     /\ rState' = [rState EXCEPT ![r] = REPLAY_WAL]
     /\ rBurned' = [rBurned EXCEPT ![r] = <<>>]
     /\ UNCHANGED <<manifest, checkpoints, auxUsedValues, auxAttemptKey, auxCommitted,
                    rOperation, rManifest, rAppliedSeq, rPendingValue, rMachineData, rPendingCp>>
  BY <1>q, <1>k DEF DeleteOwnLogSegment, auxVars
<1>2 key0 = WPKey(r) BY <1>k DEF WPKey
<1>3 /\ rState[r] \in WPendSt
     /\ rOperation[r] = WRITE
     /\ rPendingValue[r] \in Seq(Values) /\ Len(rPendingValue[r]) >= 1
     /\ WMOK(rManifest[r])
  BY <1>1, <1>a DEF WRInv, WPendSt
<1>4 /\ DOMAIN logSegments' \subseteq DOMAIN logSegments
     /\ \A id \in DOMAIN logSegments' : logSegments'[id] = logSegments[id]
     /\ \A id \in DOMAIN logSegments :
           (id # id0 \/ logSegments[id].attemptKey # key0) => WLsKeep(id)
  BY <1>1 DEF RemoveKey, WLsKeep
<1>5 \A sr : WCSeg(sr) => WLsKeep(sr.id)
  BY <1>2, <1>3, <1>4 DEF WCSeg
<1>6 \A q \in Replicas : q # r => WLocalSame(q)
  BY <1>0, <1>1 DEF WLocalSame, TypeOK, WGDom
<1>7 /\ rState'[r] = REPLAY_WAL
     /\ rPendingSegment'[r] = None
     /\ rCandidateSeq'[r] = rManifest[r].headSeq + 1
     /\ rBurned'[r] = <<>>
  BY <1>0, <1>1 DEF TypeOK, WGDom
<1>8 WPendView BY <1>6, <1>7, <1>1 DEF WPendView, WLocalSame, WPKey, WPendSt
<1>9 WCpExt BY <1>1 DEF WCpExt
<1>10 TypeOK'
  <2>1 rManifest[r] \in ManifestType BY <1>3 DEF WMOK, WMStruct
  <2>2 rManifest[r].headSeq + 1 \in Nat BY <2>1 DEF ManifestType
  <2>3 \A id \in DOMAIN logSegments' : id \in Nat /\ ValidLogSegmentType(logSegments'[id])
    BY <1>0, <1>4 DEF TypeOK
  <2>4 \A q \in Replicas : ValidPendingSegment(rPendingSegment'[q])
    BY <1>0, <1>1 DEF TypeOK, ValidPendingSegment, WGDom
  <2>5 rState' \in [Replicas -> {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT,
                                CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT,
                                DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT,
                                ILLEGAL_STATE}]
    BY <1>0, <1>1 DEF TypeOK
  <2>6 rCandidateSeq' \in [Replicas -> Nat] /\ rBurned' \in [Replicas -> Seq(BurnedType)]
    BY <1>0, <1>1, <2>2 DEF TypeOK
  <2> QED BY <1>0, <1>1, <2>3, <2>4, <2>5, <2>6 DEF TypeOK
<1>11 WGKeys'
  BY <1>0, <1>6, <1>7 DEF WGKeys, WLocalSame, WPKey, WPendSt
<1>12 WGLS' BY <1>0, <1>1, <1>4 DEF WGLS
<1>13 WGCP' BY <1>0, <1>1 DEF WGCP
<1>14 WGAux' BY <1>0, <1>1 DEF WGAux
<1>15 WGDom' BY <1>0, <1>1 DEF WGDom
<1>16 WMOK(manifest)'
  <2>1 PICK MM : MM = manifest OBVIOUS
  <2>2 WMOK(MM)' BY <1>0, <1>1, <1>5, <1>8, <1>9, <2>1, WMOKFrame
  <2> QED BY <2>1, <2>2, <1>1
<1>17 \A q \in Replicas : q # r => WRInv(q)'
  <2> SUFFICES ASSUME NEW q \in Replicas, q # r PROVE WRInv(q)' OBVIOUS
  <2>1 rState[q] = CAS_MANIFEST /\ rAppliedSeq[q] = manifest.headSeq => WLsKeep(WPRef(q).id)
    <3> SUFFICES ASSUME rState[q] = CAS_MANIFEST, rAppliedSeq[q] = manifest.headSeq
                 PROVE  WLsKeep(WPRef(q).id)
      OBVIOUS
    <3>1 WPresent(q) BY <1>0 DEF WRInv
    <3>2 WPKey(q) # WPKey(r) BY <1>0, <1>3 DEF WGKeys, WPendSt
    <3>3 WPRef(q).id \in DOMAIN logSegments /\ logSegments[WPRef(q).id].attemptKey = WPKey(q)
      BY <3>1 DEF WPresent, WPKey
    <3> QED BY <3>2, <3>3, <1>2, <1>4
  <2>2 auxAttemptKey' \in Nat /\ auxAttemptKey <= auxAttemptKey' BY <1>0, <1>1 DEF TypeOK
  <2> QED BY <1>0, <1>1, <1>5, <1>6, <1>8, <1>9, <2>1, <2>2, WOtherFrame
<1>18 WRInv(r)'
  <2>1 WMOK(rManifest[r])' BY <1>0, <1>1, <1>5, <1>8, <1>9, <1>3, WMOKKeep DEF WInv
  <2> QED BY <1>0, <1>1, <1>a, <1>3, <1>7, <2>1 DEF WRInv, WPendSt, WWSt, WAllSt, TypeOK
<1> QED BY <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18 DEF WInv

LEMMA WActDeleteBurned ==
  ASSUME WInv, NEW r \in Replicas, DeleteOneBurnedLogSegment(r)
  PROVE  WInv'
<1> USE WLabelsDistinct
<1>0 /\ TypeOK /\ WGKeys /\ WGLS /\ WGCP /\ WGAux /\ WGDom /\ WMOK(manifest)
     /\ \A q \in Replicas : WRInv(q)
  BY DEF WInv
<1>a WRInv(r) BY <1>0
<1>b PICK b : b = Head(rBurned[r]) OBVIOUS
<1>1 /\ rState[r] = DELETE_BURNED_SEGMENTS
     /\ logSegments' = IF b.id \in DOMAIN logSegments /\ logSegments[b.id].attemptKey = b.attemptKey
                       THEN RemoveKey(logSegments, b.id) ELSE logSegments
     /\ rBurned' = [rBurned EXCEPT ![r] = Tail(rBurned[r])]
     /\ \/ /\ Len(rBurned[r]) = 1
           /\ rState' = [rState EXCEPT ![r] = READY]
           /\ rOperation' = [rOperation EXCEPT ![r] = READY]
        \/ /\ Len(rBurned[r]) # 1
           /\ UNCHANGED <<rState, rOperation>>
     /\ UNCHANGED <<manifest, checkpoints, auxUsedValues, auxAttemptKey, auxCommitted,
                    rAppliedSeq, rManifest, rPendingValue, rMachineData, rCandidateSeq,
                    rPendingSegment, rPendingCp>>
  BY <1>b DEF DeleteOneBurnedLogSegment, TransitionToReady, auxVars
<1>2 /\ Len(rBurned[r]) >= 1 /\ WBurnDel(r) /\ rBurned[r] \in Seq(BurnedType)
     /\ rAppliedSeq[r] = rManifest[r].headSeq /\ rOperation[r] = WRITE
     /\ rPendingSegment[r] = None /\ WMOK(rManifest[r])
  BY <1>a, <1>1, <1>0 DEF WRInv, TypeOK, WPendSt
<1>3 /\ b = rBurned[r][1]
     /\ b.id \notin DOMAIN auxCommitted /\ b.id < manifest.headSeq
     /\ b.id \in Nat /\ manifest.headSeq \in Nat
  BY <1>b, <1>2, <1>0 DEF WBurnDel, BurnedType, TypeOK, ManifestType
<1>4 /\ DOMAIN logSegments' \subseteq DOMAIN logSegments
     /\ \A id \in DOMAIN logSegments' : logSegments'[id] = logSegments[id]
     /\ \A id \in DOMAIN logSegments : id # b.id => WLsKeep(id)
  BY <1>1 DEF RemoveKey, WLsKeep
<1>5 \A sr : WCSeg(sr) => WLsKeep(sr.id)
  BY <1>3, <1>4 DEF WCSeg
<1>6 /\ \A q \in Replicas : q # r => WLocalSame(q)
     /\ rState'[r] \in {READY, DELETE_BURNED_SEGMENTS}
  BY <1>0, <1>1 DEF WLocalSame, TypeOK
<1>7 \A q \in Replicas : rState'[q] \in WPendSt <=> rState[q] \in WPendSt
  BY <1>1, <1>6 DEF WLocalSame, WPendSt
<1>8 WPendView BY <1>1, <1>7 DEF WPendView, WPKey
<1>9 WCpExt BY <1>1 DEF WCpExt
<1>10 TypeOK'
  <2>1 Tail(rBurned[r]) \in Seq(BurnedType) BY <1>2
  <2>2 \A id \in DOMAIN logSegments' : id \in Nat /\ ValidLogSegmentType(logSegments'[id])
    BY <1>0, <1>4 DEF TypeOK
  <2>3 rBurned' \in [Replicas -> Seq(BurnedType)] BY <1>0, <1>1, <2>1 DEF TypeOK
  <2>4 rState' \in [Replicas -> {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT,
                                CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT,
                                DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT,
                                ILLEGAL_STATE}]
       /\ rOperation' \in [Replicas -> {IDLE, READY, REPLICATE, WRITE, CHECKPOINT}]
    BY <1>0, <1>1 DEF TypeOK
  <2> QED BY <1>0, <1>1, <2>2, <2>3, <2>4 DEF TypeOK
<1>11 WGKeys' BY <1>0, <1>1, <1>7 DEF WGKeys, WPKey
<1>12 WGLS' BY <1>0, <1>1, <1>4 DEF WGLS
<1>13 WGCP' BY <1>0, <1>1 DEF WGCP
<1>14 WGAux' BY <1>0, <1>1 DEF WGAux
<1>15 WGDom' BY <1>0, <1>1 DEF WGDom
<1>16 WMOK(manifest)'
  <2>1 PICK MM : MM = manifest OBVIOUS
  <2>2 WMOK(MM)' BY <1>0, <1>1, <1>5, <1>8, <1>9, <2>1, WMOKFrame
  <2> QED BY <2>1, <2>2, <1>1
<1>17 \A q \in Replicas : q # r => WRInv(q)'
  <2> SUFFICES ASSUME NEW q \in Replicas, q # r PROVE WRInv(q)' OBVIOUS
  <2>1 rState[q] = CAS_MANIFEST /\ rAppliedSeq[q] = manifest.headSeq => WLsKeep(WPRef(q).id)
    <3> SUFFICES ASSUME rState[q] = CAS_MANIFEST, rAppliedSeq[q] = manifest.headSeq
                 PROVE  WLsKeep(WPRef(q).id)
      OBVIOUS
    <3>1 WPresent(q) /\ WPendOK(q) BY <1>0 DEF WRInv, WPendSt
    <3>2 /\ WPRef(q).id = WPRef(q).firstSeq /\ rAppliedSeq[q] < WPRef(q).firstSeq
         /\ WPRef(q).firstSeq \in Nat
      BY <3>1 DEF WPendOK, LogSegmentRefType
    <3>3 WPRef(q).id # b.id BY <3>2, <1>3
    <3>4 WPRef(q).id \in DOMAIN logSegments BY <3>1 DEF WPresent
    <3> QED BY <3>3, <3>4, <1>4
  <2>2 auxAttemptKey' \in Nat /\ auxAttemptKey <= auxAttemptKey' BY <1>0, <1>1 DEF TypeOK
  <2> QED BY <1>0, <1>1, <1>5, <1>6, <1>8, <1>9, <2>1, <2>2, WOtherFrame
<1>18 WRInv(r)'
  <2>1 WMOK(rManifest[r])' BY <1>0, <1>1, <1>5, <1>8, <1>9, <1>2, WMOKKeep DEF WInv
  <2>2 rBurned'[r] = Tail(rBurned[r]) BY <1>0, <1>1 DEF TypeOK
  <2>3 CASE Len(rBurned[r]) = 1
    <3>1 rState'[r] = READY /\ rOperation'[r] = READY BY <2>3, <1>1, <1>0 DEF TypeOK
    <3>2 Tail(rBurned[r]) = <<>> BY <2>3, <1>2
    <3> QED BY <1>0, <1>1, <1>a, <1>2, <2>1, <2>2, <3>1, <3>2 DEF WRInv, WPendSt, WWSt, WAllSt, TypeOK
  <2>4 CASE Len(rBurned[r]) # 1
    <3>1 rState'[r] = DELETE_BURNED_SEGMENTS /\ rOperation'[r] = WRITE BY <2>4, <1>1, <1>2
    <3>2 Len(Tail(rBurned[r])) >= 1 BY <2>4, <1>2
    <3>3 WBurnDel(r)'
      <4>1 \A i \in 1..Len(Tail(rBurned[r])) : Tail(rBurned[r])[i] = rBurned[r][i + 1]
           /\ i + 1 \in 1..Len(rBurned[r])
        BY <1>2
      <4> QED BY <4>1, <2>2, <1>1, <1>2 DEF WBurnDel
    <3> QED BY <1>0, <1>1, <1>a, <1>2, <2>1, <2>2, <3>1, <3>2, <3>3 DEF WRInv, WPendSt, WWSt, WAllSt, TypeOK
  <2> QED BY <2>3, <2>4
<1> QED BY <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18 DEF WInv

LEMMA WCommitFail ==
  ASSUME WInv, NEW r \in Replicas, CommitCheckpoint(r),
         rManifest[r].version # manifest.version
  PROVE  WInv'
<1> USE WLabelsDistinct
<1>0 /\ TypeOK /\ WGKeys /\ WGLS /\ WGCP /\ WGAux /\ WGDom /\ WMOK(manifest)
     /\ \A q \in Replicas : WRInv(q)
  BY DEF WInv
<1>a WRInv(r) BY <1>0
<1>1 /\ rState[r] = COMMIT_CHECKPOINT
     /\ rState' = [rState EXCEPT ![r] = READY]
     /\ rOperation' = [rOperation EXCEPT ![r] = READY]
     /\ rPendingCp' = [rPendingCp EXCEPT ![r] = None]
     /\ UNCHANGED <<manifest, rManifest, checkpoints, logSegments, auxUsedValues, auxAttemptKey,
                    auxCommitted, rAppliedSeq, rMachineData, rBurned, rCandidateSeq,
                    rPendingSegment, rPendingValue>>
  BY DEF CommitCheckpoint, TransitionToReady, auxVars
<1>2 \A q \in Replicas : q # r => WLocalSame(q)
  BY <1>0, <1>1 DEF WLocalSame, TypeOK
<1>3 \A q \in Replicas : rState'[q] \in WPendSt <=> rState[q] \in WPendSt
  BY <1>0, <1>1 DEF TypeOK, WPendSt
<1>4 /\ WGKeys' /\ WGLS' /\ WGCP' /\ WGAux' /\ WGDom' /\ WMOK(manifest)'
     /\ \A q \in Replicas : q # r => WRInv(q)'
     /\ WPendView /\ WCpExt /\ (\A sr : WCSeg(sr) => WLsKeep(sr.id))
  BY <1>0, <1>1, <1>2, <1>3, WQuietGlobal DEF WGDom, WInv
<1>5 TypeOK' BY <1>0, <1>1 DEF TypeOK
<1>6 WRInv(r)'
  <2>1 WMOK(rManifest[r])' BY <1>0, <1>1, <1>4, WMOKKeep DEF WInv
  <2>2 rState'[r] = READY /\ rOperation'[r] = READY BY <1>0, <1>1 DEF TypeOK
  <2> QED BY <1>0, <1>1, <1>a, <2>1, <2>2 DEF WRInv, WPendSt, WWSt, WAllSt, TypeOK
<1> QED BY <1>4, <1>5, <1>6 DEF WInv

LEMMA WCommitSucc ==
  ASSUME WInv, NEW r \in Replicas, CommitCheckpoint(r),
         rManifest[r].version = manifest.version
  PROVE  WInv'
<1> USE WLabelsDistinct
<1>0 /\ TypeOK /\ WGKeys /\ WGLS /\ WGCP /\ WGAux /\ WGDom /\ WMOK(manifest)
     /\ \A q \in Replicas : WRInv(q)
  BY DEF WInv
<1>a WRInv(r) BY <1>0
<1>c PICK c : c = rPendingCp[r] OBVIOUS
<1>t PICK T : T = {s \in rManifest[r].logSegments : s.firstSeq > c.seq} OBVIOUS
<1>p PICK S : S = [rManifest[r] EXCEPT !.logSegments = T, !.checkpoint = c, !.version = @ + 1]
  OBVIOUS
<1> DEFINE WmHc == manifest.headSeq
<1>A /\ rState[r] = COMMIT_CHECKPOINT
     /\ manifest' = S
     /\ rManifest' = [rManifest EXCEPT ![r] = S]
     /\ rState' = [rState EXCEPT ![r] = READY]
     /\ rOperation' = [rOperation EXCEPT ![r] = READY]
     /\ rPendingCp' = [rPendingCp EXCEPT ![r] = None]
     /\ UNCHANGED <<checkpoints, logSegments, auxUsedValues, auxAttemptKey, auxCommitted,
                    rAppliedSeq, rMachineData, rBurned, rCandidateSeq, rPendingSegment, rPendingValue>>
  BY <1>c, <1>t, <1>p DEF CommitCheckpoint, TrimmedSegments, TransitionToReady, auxVars
<1>1 rManifest[r] = manifest
  <2>1 WMOK(rManifest[r]) BY <1>a, <1>A DEF WRInv
  <2> QED BY <2>1 DEF WMOK, WMRel
<1>2 /\ WCPOK(c) /\ WCP(manifest) < c.seq
     /\ \E s0 \in manifest.logSegments : s0.lastSeq = c.seq
     /\ rAppliedSeq[r] = WmHc /\ rBurned[r] = <<>> /\ rPendingSegment[r] = None
     /\ rMachineData[r] = WPre(auxCommitted, rAppliedSeq[r])
     /\ WBnd(manifest, rAppliedSeq[r])
  BY <1>a, <1>1, <1>c, <1>A DEF WRInv, WPendSt
<1>3 PICK s0 \in manifest.logSegments : s0.lastSeq = c.seq BY <1>2
<1>4 /\ manifest \in ManifestType /\ WmHc \in Nat
     /\ c \in CheckpointRefType /\ c.seq \in Nat /\ c # None
     /\ WCP(manifest) \in Nat
     /\ WMStruct(manifest) /\ WMStore(manifest)
     /\ auxAttemptKey \in Nat
     /\ rAppliedSeq[r] \in Nat
  BY <1>0, <1>2, WCPNat, SentinelDomain DEF TypeOK, WCPOK, CheckpointRefType, WMOK
<1>5 /\ \A s \in manifest.logSegments : s.firstSeq \in Nat /\ s.lastSeq \in Nat
     /\ s0.lastSeq <= WmHc
  BY <1>4 DEF ManifestType, LogSegmentRefType, WMStruct
<1>6 \A s \in manifest.logSegments : s \in T \/ s.lastSeq <= c.seq
  <2> SUFFICES ASSUME NEW s \in manifest.logSegments, s \notin T PROVE s.lastSeq <= c.seq
    OBVIOUS
  <2>1 s.firstSeq <= s0.lastSeq BY <1>1, <1>t, <1>3, <1>4, <1>5
  <2>2 s.lastSeq <= s0.lastSeq BY <2>1, <1>4, WTrimLe
  <2> QED BY <2>2, <1>3
<1>s /\ S.headSeq = WmHc
     /\ S.logSegments = T
     /\ S.checkpoint = c
     /\ S.version = manifest.version + 1
     /\ S \in ManifestType
     /\ WCP(S) = c.seq
     /\ T \subseteq manifest.logSegments
  <2>1 S = [manifest EXCEPT !.logSegments = T, !.checkpoint = c, !.version = manifest.version + 1]
    BY <1>1, <1>p
  <2>2 T \subseteq manifest.logSegments BY <1>1, <1>t
  <2>3 /\ S.headSeq = WmHc /\ S.logSegments = T /\ S.checkpoint = c
       /\ S.version = manifest.version + 1
    BY <2>1, <1>4 DEF ManifestType
  <2>4 S \in ManifestType BY <2>1, <2>2, <1>4 DEF ManifestType
  <2>5 WCP(S) = c.seq BY <2>3, <1>4 DEF WCP
  <2> QED BY <2>2, <2>3, <2>4, <2>5
\* Frame facts
<1>r /\ rState'[r] = READY /\ rOperation'[r] = READY
     /\ \A q \in Replicas : q # r => WLocalSame(q)
     /\ \A q \in Replicas : rState'[q] \in WPendSt <=> rState[q] \in WPendSt
  BY <1>0, <1>A DEF WLocalSame, TypeOK, WPendSt
<1>7 WPendView BY <1>A, <1>r DEF WPendView, WPKey
<1>8 WCpExt BY <1>A DEF WCpExt
<1>9 \A sr : WCSeg(sr) => WLsKeep(sr.id) BY <1>A DEF WLsKeep, WCSeg
<1>10 WAuxExt BY <1>A DEF WAuxExt
\* The new manifest
<1>11 WMStruct(S)
  <2>1 WCP(S) <= S.headSeq BY <1>s, <1>3, <1>4, <1>5
  <2>2 \A s \in S.logSegments :
          /\ s.id = s.firstSeq /\ 1 <= s.firstSeq /\ s.firstSeq <= s.lastSeq
          /\ s.lastSeq <= S.headSeq /\ WCP(S) < s.firstSeq
    BY <1>s, <1>t, <1>1, <1>4 DEF WMStruct
  <2>3 \A s1, s2 \in S.logSegments :
          s1 # s2 /\ s1.firstSeq <= s2.firstSeq => s1.lastSeq < s2.firstSeq
    BY <1>s, <1>4 DEF WMStruct
  <2> QED BY <1>s, <2>1, <2>2, <2>3 DEF WMStruct
<1>12 WMStore(S)'
  <2>1 S.headSeq = 0 \/ S.headSeq \in DOMAIN auxCommitted' BY <1>s, <1>A, <1>0 DEF WGAux
  <2>2 WCPOK(c)'
    <3>1 c.seq <= WmHc BY <1>3, <1>4, <1>5
    <3>2 DOMAIN auxCommitted' \subseteq Int BY <1>A, <1>0 DEF WGAux
    <3> QED BY <1>2, <1>4, <1>8, <1>10, <3>1, <3>2, WCPOKFrame
  <2>3 \A s \in S.logSegments : WCSeg(s)'
    <3> SUFFICES ASSUME NEW s \in S.logSegments PROVE WCSeg(s)' OBVIOUS
    <3>1 WCSeg(s) BY <1>s, <1>4 DEF WMStore
    <3> QED BY <3>1, <1>0, <1>4, <1>7, <1>9, <1>10, WCSegFrame
  <2>4 \A j \in DOMAIN auxCommitted' :
          WCP(S) < j /\ j <= S.headSeq =>
             \E s \in S.logSegments : s.firstSeq <= j /\ j <= s.lastSeq
    <3> SUFFICES ASSUME NEW j \in DOMAIN auxCommitted', WCP(S) < j, j <= S.headSeq
                 PROVE  \E s \in S.logSegments : s.firstSeq <= j /\ j <= s.lastSeq
      OBVIOUS
    <3>1 j \in DOMAIN auxCommitted /\ j \in Nat BY <1>A, <1>0 DEF WGAux
    <3>2 WCP(manifest) < j /\ j <= WmHc BY <3>1, <1>s, <1>2, <1>4
    <3>3 PICK s \in manifest.logSegments : s.firstSeq <= j /\ j <= s.lastSeq
      BY <3>1, <3>2, <1>4 DEF WMStore
    <3>4 s \in T BY <3>3, <3>1, <1>6, <1>5, <1>s, <1>4
    <3> QED BY <3>3, <3>4, <1>s
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <1>s DEF WMStore
<1>13 WMRel(S)'
  <2>1 WCP(S) \in Nat BY <1>s, WCPNat
  <2> QED BY <1>A, <1>s, <2>1 DEF WMRel, ManifestType
<1>14 WMOK(S)' BY <1>11, <1>12, <1>13 DEF WMOK
<1>15 WMOK(manifest)' BY <1>14, <1>A
<1>16 WMGrow
  BY <1>A, <1>s, <1>2, <1>4, <1>6 DEF WMGrow, ManifestType
\* Other replicas
<1>17 \A q \in Replicas : q # r => WRInv(q)'
  <2> SUFFICES ASSUME NEW q \in Replicas, q # r PROVE WRInv(q)' OBVIOUS
  <2>1 rState[q] = CAS_MANIFEST /\ rAppliedSeq[q] = manifest'.headSeq =>
          rAppliedSeq[q] = manifest.headSeq /\ WLsKeep(WPRef(q).id)
    BY <1>A, <1>s, <1>0 DEF WRInv, WPresent, WLsKeep
  <2>2 auxAttemptKey' \in Nat /\ auxAttemptKey <= auxAttemptKey' BY <1>A, <1>4
  <2>3 DOMAIN auxCommitted' \subseteq Int BY <1>A, <1>0 DEF WGAux
  <2>4 manifest' \in ManifestType BY <1>A, <1>s
  <2> QED BY <1>0, <1>7, <1>8, <1>9, <1>10, <1>16, <1>r, <2>1, <2>2, <2>3, <2>4, WOtherGrow
\* Global parts
<1>18 TypeOK'
  <2>1 rManifest' \in [Replicas -> ManifestType \union {None}] BY <1>0, <1>A, <1>s DEF TypeOK
  <2>2 rPendingCp' \in [Replicas -> CheckpointRefType \union {None}] BY <1>0, <1>A DEF TypeOK
  <2>3 rState' \in [Replicas -> {IDLE, GET_MANIFEST, REPLAY_WAL, CLAIM_SLOT,
                                CAS_MANIFEST, CHECK_SLOT, DELETE_OWN_SEGMENT,
                                DELETE_BURNED_SEGMENTS, READY, COMMIT_CHECKPOINT,
                                ILLEGAL_STATE}]
       /\ rOperation' \in [Replicas -> {IDLE, READY, REPLICATE, WRITE, CHECKPOINT}]
    BY <1>0, <1>A DEF TypeOK
  <2> QED BY <1>0, <1>A, <1>s, <2>1, <2>2, <2>3 DEF TypeOK
<1>19 WGKeys' BY <1>0, <1>A, <1>r DEF WGKeys, WPKey
<1>20 WGLS' BY <1>0, <1>A DEF WGLS
<1>21 WGCP' BY <1>0, <1>A DEF WGCP
<1>22 WGAux' BY <1>0, <1>A, <1>s DEF WGAux
<1>23 WGDom' BY <1>0, <1>A DEF WGDom
\* The replica r itself
<1>24 WRInv(r)'
  <2>1 rManifest'[r] = S BY <1>0, <1>A DEF TypeOK
  <2>2 WMOK(rManifest[r])' BY <2>1, <1>14
  <2>3 WBnd(S, rAppliedSeq[r])
    <3>1 WBnd(manifest', rAppliedSeq[r]) BY <1>2, <1>4, <1>16, <1>A, <1>s, WBndGrow
    <3> QED BY <3>1, <1>A
  <2> QED BY <1>0, <1>A, <1>r, <1>s, <1>2, <1>4, <2>1, <2>2, <2>3
          DEF WRInv, WPendSt, WWSt, WAllSt, TypeOK
<1> QED BY <1>15, <1>17, <1>18, <1>19, <1>20, <1>21, <1>22, <1>23, <1>24 DEF WInv

LEMMA WActCommitCheckpoint ==
  ASSUME WInv, NEW r \in Replicas, CommitCheckpoint(r)
  PROVE  WInv'
<1>1 CASE rManifest[r].version = manifest.version BY <1>1, WCommitSucc
<1>2 CASE rManifest[r].version # manifest.version BY <1>2, WCommitFail
<1> QED BY <1>1, <1>2

LEMMA WActStutter ==
  ASSUME WInv, UNCHANGED vars
  PROVE  WInv'
<1>0 /\ TypeOK /\ WGKeys /\ WGLS /\ WGCP /\ WGAux /\ WGDom /\ WMOK(manifest)
     /\ \A q \in Replicas : WRInv(q)
  BY DEF WInv
<1>1 UNCHANGED <<logSegments, checkpoints, manifest, rOperation, rState, rManifest, rMachineData,
                 rAppliedSeq, rPendingValue, rPendingSegment, rPendingCp, rCandidateSeq, rBurned,
                 auxUsedValues, auxAttemptKey, auxCommitted>>
  BY DEF vars, storeVars, replicaVars, auxVars
<1>2 PICK r0 \in Replicas : TRUE BY FiniteDomains
<1>3 \A q \in Replicas : WLocalSame(q) BY <1>1 DEF WLocalSame
<1>4 /\ WGKeys' /\ WGLS' /\ WGCP' /\ WGAux' /\ WGDom' /\ WMOK(manifest)'
     /\ \A q \in Replicas : q # r0 => WRInv(q)'
     /\ WPendView /\ WCpExt /\ (\A sr : WCSeg(sr) => WLsKeep(sr.id))
  <2>1 \A q \in Replicas : rState'[q] \in WPendSt <=> rState[q] \in WPendSt BY <1>1
  <2>2 DOMAIN rMachineData' = Replicas BY <1>0, <1>1 DEF WGDom
  <2> QED BY <1>0, <1>1, <1>3, <2>1, <2>2, WQuietGlobal
<1>5 WRInv(r0)'
  <2>1 rState[r0] = CAS_MANIFEST /\ rAppliedSeq[r0] = manifest.headSeq => WLsKeep(WPRef(r0).id)
    BY <1>0, <1>1 DEF WRInv, WPresent, WLsKeep
  <2>2 auxAttemptKey' \in Nat /\ auxAttemptKey <= auxAttemptKey' BY <1>0, <1>1 DEF TypeOK
  <2> QED BY <1>0, <1>1, <1>3, <1>4, <2>1, <2>2, WOtherFrame
<1>6 TypeOK' BY <1>0, <1>1 DEF TypeOK
<1> QED BY <1>4, <1>5, <1>6 DEF WInv

LEMMA WNextInv == WInv /\ [Next]_vars => WInv'
<1> SUFFICES ASSUME WInv, [Next]_vars PROVE WInv' OBVIOUS
<1>1 CASE UNCHANGED vars BY <1>1, WActStutter
<1>2 CASE Next
  <2> PICK r \in Replicas :
        \/ StartReplica(r)
        \/ ReplayWAL(r)
        \/ StartReplicate(r)
        \/ WriteCheckpoint(r)
        \/ CommitCheckpoint(r)
        \/ \E v \in SUBSET Values : StartPublish(r, v)
        \/ ClaimFreeLogSlot(r)
        \/ CheckSlot(r)
        \/ CasManifest(r)
        \/ DeleteOwnLogSegment(r)
        \/ DeleteOneBurnedLogSegment(r)
    BY <1>2 DEF Next
  <2>1 CASE StartReplica(r) BY <2>1, WActStartReplica
  <2>2 CASE ReplayWAL(r) BY <2>2, WActReplayWAL
  <2>3 CASE StartReplicate(r) BY <2>3, WActStartReplicate
  <2>4 CASE WriteCheckpoint(r) BY <2>4, WActWriteCheckpoint
  <2>5 CASE CommitCheckpoint(r) BY <2>5, WActCommitCheckpoint
  <2>6 CASE \E v \in SUBSET Values : StartPublish(r, v)
    <3>1 PICK v \in SUBSET Values : StartPublish(r, v) BY <2>6
    <3> QED BY <3>1, WActStartPublish
  <2>7 CASE ClaimFreeLogSlot(r) BY <2>7, WActClaimFreeLogSlot
  <2>8 CASE CheckSlot(r) BY <2>8, WActCheckSlot
  <2>9 CASE CasManifest(r) BY <2>9, WActCasManifest
  <2>10 CASE DeleteOwnLogSegment(r) BY <2>10, WActDeleteOwn
  <2>11 CASE DeleteOneBurnedLogSegment(r) BY <2>11, WActDeleteBurned
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11
<1> QED BY <1>1, <1>2

LEMMA WSpecInv == Spec => []WInv
<1>1 Init => WInv BY WInitInv
<1>2 WInv /\ [Next]_vars => WInv' BY WNextInv
<1> QED BY <1>1, <1>2, WTL!PTL DEF Spec

LEMMA WInvTypeOK == WInv => TypeOK
  BY DEF WInv

LEMMA WInvValidReplicas == WInv => ValidReplicas
<1> SUFFICES ASSUME WInv, NEW r \in Replicas
             PROVE  rState[r] /= ILLEGAL_STATE /\ (rState[r] = READY => rOperation[r] = READY)
  BY DEF ValidReplicas
<1>1 WRInv(r) BY DEF WInv
<1> QED BY <1>1, WLabelsDistinct DEF WRInv, WAllSt

LEMMA WInvValidManifest == WInv => ValidManifest
<1> SUFFICES ASSUME WInv PROVE ValidManifest OBVIOUS
<1>0 TypeOK /\ WGAux /\ WMOK(manifest) BY DEF WInv
<1>1 /\ manifest \in ManifestType /\ manifest.headSeq \in Nat
     /\ WCP(manifest) \in Nat /\ WCP(manifest) <= manifest.headSeq
  <2>1 manifest \in ManifestType BY <1>0 DEF TypeOK
  <2>2 manifest.headSeq \in Nat BY <2>1 DEF ManifestType
  <2>3 WCP(manifest) \in Nat BY <2>1, WCPNat
  <2>4 WCP(manifest) <= manifest.headSeq BY <1>0 DEF WMOK, WMStruct
  <2> QED BY <2>1, <2>2, <2>3, <2>4
<1>2 \A s \in manifest.logSegments :
        /\ s.id = s.firstSeq /\ 1 <= s.firstSeq /\ s.firstSeq <= s.lastSeq
        /\ s.lastSeq <= manifest.headSeq /\ WCP(manifest) < s.firstSeq
        /\ s.firstSeq \in Nat /\ s.lastSeq \in Nat
  BY <1>0, <1>1 DEF WMOK, WMStruct, ManifestType, LogSegmentRefType
<1>3 \A s1, s2 \in manifest.logSegments :
        s1 # s2 /\ s1.firstSeq <= s2.firstSeq => s1.lastSeq < s2.firstSeq
  BY <1>0 DEF WMOK, WMStruct
<1>4 ~\E s1, s2 \in manifest.logSegments :
        /\ s1.id /= s2.id
        /\ s1.firstSeq < s2.firstSeq
        /\ s1.lastSeq >= s2.firstSeq
  BY <1>2, <1>3
<1>5 WCP(manifest) < manifest.headSeq =>
        \E s \in manifest.logSegments : s.lastSeq = manifest.headSeq
  <2> SUFFICES ASSUME WCP(manifest) < manifest.headSeq
               PROVE  \E s \in manifest.logSegments : s.lastSeq = manifest.headSeq
    OBVIOUS
  <2>1 manifest.headSeq \in DOMAIN auxCommitted BY <1>0, <1>1 DEF WGAux
  <2>2 \E s \in manifest.logSegments :
          s.firstSeq <= manifest.headSeq /\ manifest.headSeq <= s.lastSeq
    BY <1>0, <1>1, <2>1 DEF WMOK, WMStore
  <2> QED BY <2>2, <1>2, <1>1
<1>6 ~\E s \in manifest.logSegments : s.firstSeq > manifest.headSeq BY <1>2, <1>1
<1>7 manifest.headSeq = MaxOrDef(DOMAIN auxCommitted, 0)
  <2>1 /\ DOMAIN auxCommitted \subseteq 1..manifest.headSeq
       /\ (manifest.headSeq = 0 \/ manifest.headSeq \in DOMAIN auxCommitted)
    BY <1>0 DEF WGAux
  <2>2 CASE DOMAIN auxCommitted = {}
    BY <2>1, <2>2, <1>1 DEF MaxOrDef
  <2>3 CASE DOMAIN auxCommitted # {}
    <3>1 manifest.headSeq \in DOMAIN auxCommitted BY <2>1, <2>3, <1>1
    <3>2 \A y \in DOMAIN auxCommitted : manifest.headSeq >= y BY <2>1, <1>1
    <3>3 /\ Max(DOMAIN auxCommitted) \in DOMAIN auxCommitted
         /\ \A y \in DOMAIN auxCommitted : Max(DOMAIN auxCommitted) >= y
      BY <3>1, <3>2 DEF Max
    <3>4 Max(DOMAIN auxCommitted) = manifest.headSeq BY <3>1, <3>3, <2>1, <1>1
    <3> QED BY <3>4, <2>3 DEF MaxOrDef
  <2> QED BY <2>2, <2>3
<1> QED BY <1>1, <1>4, <1>5, <1>6, <1>7 DEF ValidManifest, WCP

LEMMA WInvValidLogSegments == WInv => ValidLogSegments
<1> SUFFICES ASSUME WInv, NEW segRef \in manifest.logSegments
             PROVE  /\ segRef.firstSeq = Min(DOMAIN ReadLogSegment(segRef.id).entries)
                    /\ segRef.lastSeq = Max(DOMAIN ReadLogSegment(segRef.id).entries)
  BY DEF ValidLogSegments
<1>0 TypeOK /\ WMOK(manifest) BY DEF WInv
<1>1 WCSeg(segRef) BY <1>0 DEF WMOK, WMStore
<1>2 ReadLogSegment(segRef.id) = logSegments[segRef.id] BY <1>1 DEF ReadLogSegment, WCSeg
<1>3 DOMAIN logSegments[segRef.id].entries = segRef.firstSeq..segRef.lastSeq
  BY <1>1 DEF WCSeg, WSegE
<1>4 segRef.firstSeq \in Nat /\ segRef.lastSeq \in Nat /\ segRef.firstSeq <= segRef.lastSeq
  BY <1>0 DEF WMOK, WMStruct, ManifestType, LogSegmentRefType
<1>5 Min(segRef.firstSeq..segRef.lastSeq) = segRef.firstSeq
  <2>1 /\ segRef.firstSeq \in segRef.firstSeq..segRef.lastSeq
       /\ \A y \in segRef.firstSeq..segRef.lastSeq : segRef.firstSeq =< y
    BY <1>4
  <2>2 /\ Min(segRef.firstSeq..segRef.lastSeq) \in segRef.firstSeq..segRef.lastSeq
       /\ \A y \in segRef.firstSeq..segRef.lastSeq : Min(segRef.firstSeq..segRef.lastSeq) =< y
    BY <2>1 DEF Min
  <2> QED BY <2>2, <1>4
<1>6 Max(segRef.firstSeq..segRef.lastSeq) = segRef.lastSeq
  <2>1 /\ segRef.lastSeq \in segRef.firstSeq..segRef.lastSeq
       /\ \A y \in segRef.firstSeq..segRef.lastSeq : segRef.lastSeq >= y
    BY <1>4
  <2>2 /\ Max(segRef.firstSeq..segRef.lastSeq) \in segRef.firstSeq..segRef.lastSeq
       /\ \A y \in segRef.firstSeq..segRef.lastSeq : Max(segRef.firstSeq..segRef.lastSeq) >= y
    BY <2>1 DEF Max
  <2> QED BY <2>2, <1>4
<1> QED BY <1>2, <1>3, <1>5, <1>6

LEMMA WInvPrefix == WInv => ReplicaStateIsCommittedPrefix
<1> SUFFICES ASSUME WInv, NEW r \in Replicas
             PROVE  IsPrefixOfComitted(rMachineData[r], rAppliedSeq[r])
  BY DEF ReplicaStateIsCommittedPrefix
<1>0 TypeOK /\ WGAux /\ WRInv(r) BY DEF WInv
<1>1 rMachineData[r] = WPre(auxCommitted, rAppliedSeq[r]) BY <1>0 DEF WRInv
<1>2 rAppliedSeq[r] \in Nat /\ DOMAIN auxCommitted \subseteq Nat BY <1>0 DEF TypeOK, WGAux
<1> QED BY <1>1, <1>2 DEF IsPrefixOfComitted, WPre

LEMMA WInvMRCS == WInv => ManifestRepresentsCommittedState
<1> SUFFICES ASSUME WInv, NEW seq \in DOMAIN auxCommitted
             PROVE  /\ seq <= WCP(manifest) =>
                         /\ seq \in DOMAIN checkpoints[manifest.checkpoint.id].entries
                         /\ checkpoints[manifest.checkpoint.id].entries[seq] = auxCommitted[seq]
                         /\ Max(DOMAIN checkpoints[manifest.checkpoint.id].entries) = WCP(manifest)
                    /\ seq > WCP(manifest) =>
                         \E segRef \in manifest.logSegments :
                            /\ seq >= segRef.firstSeq
                            /\ seq <= segRef.lastSeq
                            /\ seq \in (DOMAIN ReadLogSegment(segRef.id).entries)
                            /\ ReadLogSegment(segRef.id).entries[seq] = auxCommitted[seq]
  BY DEF ManifestRepresentsCommittedState, WCP
<1>0 TypeOK /\ WGAux /\ WMOK(manifest) BY DEF WInv
<1>1 /\ manifest \in ManifestType /\ manifest.headSeq \in Nat
     /\ DOMAIN auxCommitted \subseteq 1..manifest.headSeq
     /\ seq \in Nat /\ 1 <= seq /\ seq <= manifest.headSeq
  BY <1>0 DEF TypeOK, WGAux
<1>2 WCP(manifest) \in Nat BY <1>1, WCPNat
<1>3 seq <= WCP(manifest) =>
        /\ seq \in DOMAIN checkpoints[manifest.checkpoint.id].entries
        /\ checkpoints[manifest.checkpoint.id].entries[seq] = auxCommitted[seq]
        /\ Max(DOMAIN checkpoints[manifest.checkpoint.id].entries) = WCP(manifest)
  <2> SUFFICES ASSUME seq <= WCP(manifest)
               PROVE  /\ seq \in DOMAIN checkpoints[manifest.checkpoint.id].entries
                      /\ checkpoints[manifest.checkpoint.id].entries[seq] = auxCommitted[seq]
                      /\ Max(DOMAIN checkpoints[manifest.checkpoint.id].entries) = WCP(manifest)
    OBVIOUS
  <2>1 manifest.checkpoint # None BY <1>1, <1>2 DEF WCP
  <2>2 PICK c : c = manifest.checkpoint OBVIOUS
  <2>3 WCPOK(c) BY <2>1, <2>2, <1>0 DEF WMOK, WMStore
  <2>4 WCP(manifest) = c.seq BY <2>1, <2>2 DEF WCP
  <2>5 /\ checkpoints[c.id].entries = WPre(auxCommitted, c.seq)
       /\ c.seq \in DOMAIN auxCommitted /\ c.seq \in Nat
    BY <2>3 DEF WCPOK, CheckpointRefType
  <2>6 /\ seq \in DOMAIN WPre(auxCommitted, c.seq)
       /\ WPre(auxCommitted, c.seq)[seq] = auxCommitted[seq]
    BY <2>4, <2>5 DEF WPre
  <2>7 Max(DOMAIN WPre(auxCommitted, c.seq)) = c.seq
    <3> DEFINE WDcp == {j \in DOMAIN auxCommitted : j <= c.seq}
    <3>1 DOMAIN WPre(auxCommitted, c.seq) = WDcp BY DEF WPre
    <3>2 c.seq \in WDcp /\ \A y \in WDcp : c.seq >= y BY <2>5, <1>1
    <3>3 Max(WDcp) \in WDcp /\ \A y \in WDcp : Max(WDcp) >= y BY <3>2 DEF Max
    <3>4 Max(WDcp) = c.seq BY <3>2, <3>3, <2>5, <1>1
    <3> QED BY <3>1, <3>4
  <2> QED BY <2>2, <2>4, <2>5, <2>6, <2>7
<1>4 seq > WCP(manifest) =>
        \E segRef \in manifest.logSegments :
           /\ seq >= segRef.firstSeq
           /\ seq <= segRef.lastSeq
           /\ seq \in (DOMAIN ReadLogSegment(segRef.id).entries)
           /\ ReadLogSegment(segRef.id).entries[seq] = auxCommitted[seq]
  <2> SUFFICES ASSUME seq > WCP(manifest)
               PROVE  \E segRef \in manifest.logSegments :
                         /\ seq >= segRef.firstSeq
                         /\ seq <= segRef.lastSeq
                         /\ seq \in (DOMAIN ReadLogSegment(segRef.id).entries)
                         /\ ReadLogSegment(segRef.id).entries[seq] = auxCommitted[seq]
    OBVIOUS
  <2>1 PICK sr \in manifest.logSegments : sr.firstSeq <= seq /\ seq <= sr.lastSeq
    BY <1>0, <1>1, <1>2 DEF WMOK, WMStore
  <2>2 WCSeg(sr) BY <1>0 DEF WMOK, WMStore
  <2>3 ReadLogSegment(sr.id) = logSegments[sr.id] BY <2>2 DEF ReadLogSegment, WCSeg
  <2>4 logSegments[sr.id].entries = WSegE(auxCommitted, sr.firstSeq, sr.lastSeq)
    BY <2>2 DEF WCSeg
  <2>5 sr.firstSeq \in Nat /\ sr.lastSeq \in Nat BY <1>1 DEF ManifestType, LogSegmentRefType
  <2>6 /\ seq \in DOMAIN WSegE(auxCommitted, sr.firstSeq, sr.lastSeq)
       /\ WSegE(auxCommitted, sr.firstSeq, sr.lastSeq)[seq] = auxCommitted[seq]
    BY <2>1, <2>5, <1>1 DEF WSegE
  <2> QED BY <2>1, <2>3, <2>4, <2>6
<1> QED BY <1>3, <1>4

LEMMA WInvConsistent == WInv => ConsistentReads
<1> SUFFICES ASSUME WInv, NEW r \in Replicas, rAppliedSeq[r] = manifest.headSeq
             PROVE  rMachineData[r] = auxCommitted
  BY DEF ConsistentReads
<1>0 TypeOK /\ WGAux /\ WRInv(r) BY DEF WInv
<1>1 rMachineData[r] = WPre(auxCommitted, manifest.headSeq) BY <1>0 DEF WRInv
<1>2 /\ auxCommitted \in [DOMAIN auxCommitted -> Values]
     /\ DOMAIN auxCommitted \subseteq 1..manifest.headSeq
     /\ manifest.headSeq \in Nat
  BY <1>0 DEF WGAux, TypeOK, ManifestType
<1>3 {j \in DOMAIN auxCommitted : j <= manifest.headSeq} = DOMAIN auxCommitted BY <1>2
<1> QED BY <1>1, <1>2, <1>3 DEF WPre
\* END AGENT HELPERS

THEOREM TypeOKInvariant == Spec => []TypeOK
\* BEGIN AGENT PROOF Walgit/WalgitProof_TypeOKInvariant.tla
BY WSpecInv, WInvTypeOK, WTL!PTL
\* END AGENT PROOF Walgit/WalgitProof_TypeOKInvariant.tla

THEOREM ValidReplicasInvariant == Spec => []ValidReplicas
\* BEGIN AGENT PROOF Walgit/WalgitProof_ValidReplicasInvariant.tla
BY WSpecInv, WInvValidReplicas, WTL!PTL
\* END AGENT PROOF Walgit/WalgitProof_ValidReplicasInvariant.tla

THEOREM ValidManifestInvariant == Spec => []ValidManifest
\* BEGIN AGENT PROOF Walgit/WalgitProof_ValidManifestInvariant.tla
BY WSpecInv, WInvValidManifest, WTL!PTL
\* END AGENT PROOF Walgit/WalgitProof_ValidManifestInvariant.tla

THEOREM ValidLogSegmentsInvariant == Spec => []ValidLogSegments
\* BEGIN AGENT PROOF Walgit/WalgitProof_ValidLogSegmentsInvariant.tla
BY WSpecInv, WInvValidLogSegments, WTL!PTL
\* END AGENT PROOF Walgit/WalgitProof_ValidLogSegmentsInvariant.tla

THEOREM ReplicaStateIsCommittedPrefixInvariant == Spec => []ReplicaStateIsCommittedPrefix
\* BEGIN AGENT PROOF Walgit/WalgitProof_ReplicaStateIsCommittedPrefixInvariant.tla
BY WSpecInv, WInvPrefix, WTL!PTL
\* END AGENT PROOF Walgit/WalgitProof_ReplicaStateIsCommittedPrefixInvariant.tla

THEOREM ManifestRepresentsCommittedStateInvariant == Spec => []ManifestRepresentsCommittedState
\* BEGIN AGENT PROOF Walgit/WalgitProof_ManifestRepresentsCommittedStateInvariant.tla
BY WSpecInv, WInvMRCS, WTL!PTL
\* END AGENT PROOF Walgit/WalgitProof_ManifestRepresentsCommittedStateInvariant.tla

THEOREM ConsistentReadsInvariant == Spec => []ConsistentReads
\* BEGIN AGENT PROOF Walgit/WalgitProof_ConsistentReadsInvariant.tla
BY WSpecInv, WInvConsistent, WTL!PTL
\* END AGENT PROOF Walgit/WalgitProof_ConsistentReadsInvariant.tla
====
