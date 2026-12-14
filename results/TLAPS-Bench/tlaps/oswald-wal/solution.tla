---- MODULE OswaldProof ----
EXTENDS OswaldProofDefs

\* BEGIN AGENT HELPERS
LOCAL OswTP == INSTANCE TLAPS
LOCAL OswFS == INSTANCE FiniteSetTheorems

(***************************************************************************)
(* Bridges between the instantiated finite-set library and FiniteSets.     *)
(***************************************************************************)
LEMMA OswBridgeFin == \A S : OswFS!IsFiniteSet(S) <=> IsFiniteSet(S)
  BY OswTP!SMTT("r30") DEF OswFS!IsFiniteSet, IsFiniteSet

LEMMA OswBridgeCard == \A S : OswFS!Cardinality(S) = Cardinality(S)
  BY OswTP!Zenon DEF OswFS!Cardinality, Cardinality

LEMMA OswFinSubset ==
  ASSUME NEW S, IsFiniteSet(S), NEW T \in SUBSET S
  PROVE  /\ IsFiniteSet(T)
         /\ Cardinality(T) <= Cardinality(S)
         /\ Cardinality(S) = Cardinality(T) => S = T
  BY OswFS!FS_Subset, OswBridgeFin, OswBridgeCard, OswTP!SMTT("r30")

LEMMA OswFinAdd ==
  ASSUME NEW S, NEW x, IsFiniteSet(S)
  PROVE  /\ IsFiniteSet(S \cup {x})
         /\ Cardinality(S \cup {x}) =
              IF x \in S THEN Cardinality(S) ELSE Cardinality(S) + 1
  BY OswFS!FS_AddElement, OswBridgeFin, OswBridgeCard, OswTP!SMTT("r30")

LEMMA OswFinCardNat ==
  ASSUME NEW S, IsFiniteSet(S)
  PROVE  Cardinality(S) \in Nat
  BY OswFS!FS_CardinalityType, OswBridgeFin, OswBridgeCard, OswTP!SMTT("r30")

LEMMA OswFinEmpty == IsFiniteSet({}) /\ Cardinality({}) = 0
  BY OswFS!FS_EmptySet, OswBridgeFin, OswBridgeCard, OswTP!SMTT("r30")

LEMMA OswFinSingleton == \A x : IsFiniteSet({x}) /\ Cardinality({x}) = 1
  BY OswFS!FS_Singleton, OswBridgeFin, OswBridgeCard, OswTP!SMTT("r30")

(***************************************************************************)
(* The writer-state labels are pairwise distinct.                          *)
(***************************************************************************)
LEMMA OswCard5 ==
  ASSUME NEW a, NEW b, NEW c, NEW d, NEW e
  PROVE  Cardinality({a, b, c, d, e}) <= 5
<1>1. IsFiniteSet({a}) /\ Cardinality({a}) = 1
  BY OswFinSingleton, OswTP!SMTT("r30")
<1>2. IsFiniteSet({a, b}) /\ Cardinality({a, b}) <= 2
  <2>1. {a, b} = {a} \cup {b} BY OswTP!SMTT("r30")
  <2>2. Cardinality({a} \cup {b}) <= Cardinality({a}) + 1
    BY <1>1, OswFinAdd, OswTP!SMTT("r30")
  <2>3. QED BY <1>1, <2>1, <2>2, OswFinAdd, OswTP!SMTT("r30")
<1>3. IsFiniteSet({a, b, c}) /\ Cardinality({a, b, c}) <= 3
  <2>1. {a, b, c} = {a, b} \cup {c} BY OswTP!SMTT("r30")
  <2>2. Cardinality({a, b} \cup {c}) <= Cardinality({a, b}) + 1
    BY <1>2, OswFinAdd, OswFinCardNat, OswTP!SMTT("r30")
  <2>3. Cardinality({a, b}) \in Nat
    BY <1>2, OswFinCardNat, OswTP!SMTT("r30")
  <2>4. QED BY <1>2, <2>1, <2>2, <2>3, OswFinAdd, OswTP!SMTT("r30")
<1>4. IsFiniteSet({a, b, c, d}) /\ Cardinality({a, b, c, d}) <= 4
  <2>1. {a, b, c, d} = {a, b, c} \cup {d} BY OswTP!SMTT("r30")
  <2>2. Cardinality({a, b, c} \cup {d}) <= Cardinality({a, b, c}) + 1
    BY <1>3, OswFinAdd, OswFinCardNat, OswTP!SMTT("r30")
  <2>3. Cardinality({a, b, c}) \in Nat
    BY <1>3, OswFinCardNat, OswTP!SMTT("r30")
  <2>4. QED BY <1>3, <2>1, <2>2, <2>3, OswFinAdd, OswTP!SMTT("r30")
<1>5. QED
  <2>1. {a, b, c, d, e} = {a, b, c, d} \cup {e} BY OswTP!SMTT("r30")
  <2>2. Cardinality({a, b, c, d} \cup {e}) <= Cardinality({a, b, c, d}) + 1
    BY <1>4, OswFinAdd, OswFinCardNat, OswTP!SMTT("r30")
  <2>3. Cardinality({a, b, c, d}) \in Nat
    BY <1>4, OswFinCardNat, OswTP!SMTT("r30")
  <2>4. Cardinality({a, b, c, d, e}) = Cardinality({a, b, c, d} \cup {e})
    BY <2>1, OswTP!SMTT("r30")
  <2>5. Cardinality({a, b, c, d} \cup {e}) \in Nat
    BY <1>4, OswFinAdd, OswFinCardNat, OswTP!SMTT("r30")
  <2>6. QED BY <1>4, <2>2, <2>3, <2>4, <2>5, OswTP!SMTT("r30")

LEMMA OswLabels ==
  /\ SNAPSHOT_RECOVERY # CATCHUP_RECOVERY
  /\ SNAPSHOT_RECOVERY # VALIDATE
  /\ SNAPSHOT_RECOVERY # UPDATE_MANIFEST
  /\ SNAPSHOT_RECOVERY # READY
  /\ CATCHUP_RECOVERY # VALIDATE
  /\ CATCHUP_RECOVERY # UPDATE_MANIFEST
  /\ CATCHUP_RECOVERY # READY
  /\ VALIDATE # UPDATE_MANIFEST
  /\ VALIDATE # READY
  /\ UPDATE_MANIFEST # READY
<1> DEFINE L6 == {SNAPSHOT_RECOVERY, CATCHUP_RECOVERY, VALIDATE,
                  UPDATE_MANIFEST, READY, DELETE}
<1>0. Cardinality(L6) = 6
  BY DistinctLabels, OswTP!SMTT("r30")
<1>1. SNAPSHOT_RECOVERY # CATCHUP_RECOVERY
  <2> SUFFICES ASSUME SNAPSHOT_RECOVERY = CATCHUP_RECOVERY PROVE FALSE
    BY OswTP!SMTT("r30")
  <2>1. L6 = {CATCHUP_RECOVERY, VALIDATE, UPDATE_MANIFEST, READY, DELETE}
    BY OswTP!SMTT("r30")
  <2>2. QED BY <1>0, <2>1, OswCard5, OswTP!SMTT("r30")
<1>2. SNAPSHOT_RECOVERY # VALIDATE
  <2> SUFFICES ASSUME SNAPSHOT_RECOVERY = VALIDATE PROVE FALSE
    BY OswTP!SMTT("r30")
  <2>1. L6 = {CATCHUP_RECOVERY, VALIDATE, UPDATE_MANIFEST, READY, DELETE}
    BY OswTP!SMTT("r30")
  <2>2. QED BY <1>0, <2>1, OswCard5, OswTP!SMTT("r30")
<1>3. SNAPSHOT_RECOVERY # UPDATE_MANIFEST
  <2> SUFFICES ASSUME SNAPSHOT_RECOVERY = UPDATE_MANIFEST PROVE FALSE
    BY OswTP!SMTT("r30")
  <2>1. L6 = {CATCHUP_RECOVERY, VALIDATE, UPDATE_MANIFEST, READY, DELETE}
    BY OswTP!SMTT("r30")
  <2>2. QED BY <1>0, <2>1, OswCard5, OswTP!SMTT("r30")
<1>4. SNAPSHOT_RECOVERY # READY
  <2> SUFFICES ASSUME SNAPSHOT_RECOVERY = READY PROVE FALSE
    BY OswTP!SMTT("r30")
  <2>1. L6 = {CATCHUP_RECOVERY, VALIDATE, UPDATE_MANIFEST, READY, DELETE}
    BY OswTP!SMTT("r30")
  <2>2. QED BY <1>0, <2>1, OswCard5, OswTP!SMTT("r30")
<1>5. CATCHUP_RECOVERY # VALIDATE
  <2> SUFFICES ASSUME CATCHUP_RECOVERY = VALIDATE PROVE FALSE
    BY OswTP!SMTT("r30")
  <2>1. L6 = {SNAPSHOT_RECOVERY, VALIDATE, UPDATE_MANIFEST, READY, DELETE}
    BY OswTP!SMTT("r30")
  <2>2. QED BY <1>0, <2>1, OswCard5, OswTP!SMTT("r30")
<1>6. CATCHUP_RECOVERY # UPDATE_MANIFEST
  <2> SUFFICES ASSUME CATCHUP_RECOVERY = UPDATE_MANIFEST PROVE FALSE
    BY OswTP!SMTT("r30")
  <2>1. L6 = {SNAPSHOT_RECOVERY, VALIDATE, UPDATE_MANIFEST, READY, DELETE}
    BY OswTP!SMTT("r30")
  <2>2. QED BY <1>0, <2>1, OswCard5, OswTP!SMTT("r30")
<1>7. CATCHUP_RECOVERY # READY
  <2> SUFFICES ASSUME CATCHUP_RECOVERY = READY PROVE FALSE
    BY OswTP!SMTT("r30")
  <2>1. L6 = {SNAPSHOT_RECOVERY, VALIDATE, UPDATE_MANIFEST, READY, DELETE}
    BY OswTP!SMTT("r30")
  <2>2. QED BY <1>0, <2>1, OswCard5, OswTP!SMTT("r30")
<1>8. VALIDATE # UPDATE_MANIFEST
  <2> SUFFICES ASSUME VALIDATE = UPDATE_MANIFEST PROVE FALSE
    BY OswTP!SMTT("r30")
  <2>1. L6 = {SNAPSHOT_RECOVERY, CATCHUP_RECOVERY, UPDATE_MANIFEST, READY, DELETE}
    BY OswTP!SMTT("r30")
  <2>2. QED BY <1>0, <2>1, OswCard5, OswTP!SMTT("r30")
<1>9. VALIDATE # READY
  <2> SUFFICES ASSUME VALIDATE = READY PROVE FALSE
    BY OswTP!SMTT("r30")
  <2>1. L6 = {SNAPSHOT_RECOVERY, CATCHUP_RECOVERY, UPDATE_MANIFEST, READY, DELETE}
    BY OswTP!SMTT("r30")
  <2>2. QED BY <1>0, <2>1, OswCard5, OswTP!SMTT("r30")
<1>10. UPDATE_MANIFEST # READY
  <2> SUFFICES ASSUME UPDATE_MANIFEST = READY PROVE FALSE
    BY OswTP!SMTT("r30")
  <2>1. L6 = {SNAPSHOT_RECOVERY, CATCHUP_RECOVERY, VALIDATE, READY, DELETE}
    BY OswTP!SMTT("r30")
  <2>2. QED BY <1>0, <2>1, OswCard5, OswTP!SMTT("r30")
<1>11. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, OswTP!SMTT("r30")

(***************************************************************************)
(* Facts about the constant parameters.                                    *)
(***************************************************************************)
LEMMA OswValuesFacts ==
  /\ IsFiniteSet(Values)
  /\ Cardinality(Values) \in Nat
  /\ WritableLsns = 0 .. Cardinality(Values)
  BY FiniteDomains, OswFinCardNat, OswTP!SMTT("r30") DEF WritableLsns

(***************************************************************************)
(* Function extension by one point (TLC's @@ and :>).                      *)
(***************************************************************************)
LEMMA OswExtendOne ==
  \A f, d, e : f @@ (d :> e) =
                 [x \in (DOMAIN f) \cup {d} |-> IF x \in DOMAIN f THEN f[x] ELSE e]
  BY OswTP!Isa

(***************************************************************************)
(* Sequence facts.                                                          *)
(***************************************************************************)
LEMMA OswSeqConcat ==
  ASSUME NEW S, NEW a \in Seq(S), NEW b \in Seq(S)
  PROVE  /\ a \o b \in Seq(S)
         /\ Len(a \o b) = Len(a) + Len(b)
         /\ \A i \in 1 .. Len(a) : (a \o b)[i] = a[i]
         /\ \A i \in 1 .. Len(b) : (a \o b)[Len(a) + i] = b[i]
  BY OswTP!SMTT("r10")

LEMMA OswSeqConcatEmpty ==
  ASSUME NEW S, NEW a \in Seq(S)
  PROVE  a \o <<>> = a
  BY OswTP!SMTT("r10")

LEMMA OswSeqConcatAppend ==
  ASSUME NEW S, NEW a \in Seq(S), NEW b \in Seq(S), NEW e \in S
  PROVE  /\ a \o Append(b, e) \in Seq(S)
         /\ Len(a \o Append(b, e)) = Len(a) + Len(b) + 1
         /\ \A i \in 1 .. (Len(a) + Len(b)) : (a \o Append(b, e))[i] = (a \o b)[i]
         /\ (a \o Append(b, e))[Len(a) + Len(b) + 1] = e
  BY OswTP!SMTT("r20")

LEMMA OswSeqConcatSingle ==
  ASSUME NEW S, NEW a \in Seq(S), NEW e \in S
  PROVE  /\ a \o <<e>> \in Seq(S)
         /\ Len(a \o <<e>>) = Len(a) + 1
         /\ \A i \in 1 .. Len(a) : (a \o <<e>>)[i] = a[i]
         /\ (a \o <<e>>)[Len(a) + 1] = e
  BY OswTP!SMTT("r20")

LEMMA OswSeqExt ==
  ASSUME NEW S, NEW a \in Seq(S), NEW b \in Seq(S), Len(a) = Len(b),
         \A i \in 1 .. Len(a) : a[i] = b[i]
  PROVE  a = b
  BY OswTP!SMTT("r20")

(***************************************************************************)
(* The inductive invariant.                                                 *)
(***************************************************************************)
OswValid(w) == \/ wManifestVersion[w] = manifest.version
               \/ wSafeLsn[w] > manifest.gcWatermark

OswPend(w) == /\ wState[w] \in {CATCHUP_RECOVERY, VALIDATE}
              /\ OswValid(w)

OswInTS(s) == \/ \E l \in WritableLsns : s \in auxObsSnapshots[l]
              \/ \E w \in Writers : /\ OswPend(w)
                                    /\ s = wMachineData[w] \o wPendingApply[w]

OswAgree(s1, s2) == \A i \in 1 .. Len(s1) : i <= Len(s2) => s1[i] = s2[i]

OswChunkOK(s) == \A i \in 1 .. Len(s) :
                    i > manifest.gcWatermark => (i \in DOMAIN chunk /\ chunk[i] = s[i])

OswWInv(w) ==
  /\ wNextLsn[w] >= 1
  /\ wNextLsn[w] <= Cardinality(auxUsedValues) + 1
  /\ wSafeLsn[w] <= wNextLsn[w]
  /\ wManifestVersion[w] <= manifest.version
  /\ (wState[w] # SNAPSHOT_RECOVERY /\ wManifestVersion[w] = manifest.version)
        => manifest.gcWatermark < wNextLsn[w]
  /\ wState[w] \in {READY, UPDATE_MANIFEST} =>
        /\ wPendingApply[w] = <<>>
        /\ Len(wMachineData[w]) = wNextLsn[w] - 1
        /\ wMachineData[w] \in auxObsSnapshots[wNextLsn[w] - 1]
  /\ wState[w] \in {CATCHUP_RECOVERY, VALIDATE} =>
        Len(wMachineData[w]) + Len(wPendingApply[w]) = wNextLsn[w] - 1
  /\ wState[w] = UPDATE_MANIFEST =>
        \/ wNextLsn[w] - 1 \in DOMAIN snapshot
        \/ wNextLsn[w] - 1 <= manifest.snapshotLsn

OswStoreInv ==
  /\ DOMAIN auxObsSnapshots = WritableLsns
  /\ manifest.gcWatermark <= manifest.snapshotLsn
  /\ \A gc \in GarbageCollectors : gcWm[gc] <= manifest.gcWatermark
  /\ manifest.snapshotLsn = 0 \/ manifest.snapshotLsn \in DOMAIN snapshot
  /\ manifest.snapshotLsn <= Cardinality(auxUsedValues)
  /\ \A l \in DOMAIN chunk : 1 <= l /\ l <= Cardinality(auxUsedValues)
  /\ \A l \in DOMAIN snapshot : snapshot[l] \in auxObsSnapshots[l]
  /\ \A l \in WritableLsns : \A s \in auxObsSnapshots[l] : Len(s) = l

OswAgreeInv == \A s1, s2 : OswInTS(s1) /\ OswInTS(s2) => OswAgree(s1, s2)

OswChunkInv == \A s : OswInTS(s) => OswChunkOK(s)

OswInv == /\ TypeOK
          /\ OswStoreInv
          /\ \A w \in Writers : OswWInv(w)
          /\ OswAgreeInv
          /\ OswChunkInv

(***************************************************************************)
(* Basic consequences of the invariant.                                     *)
(***************************************************************************)
LEMMA OswUsedFacts ==
  ASSUME TypeOK
  PROVE  /\ IsFiniteSet(auxUsedValues)
         /\ Cardinality(auxUsedValues) \in Nat
         /\ Cardinality(auxUsedValues) <= Cardinality(Values)
  BY OswFinSubset, OswFinCardNat, FiniteDomains, OswTP!SMTT("r30") DEF TypeOK

LEMMA OswTSSeq ==
  ASSUME TypeOK, NEW s, OswInTS(s)
  PROVE  s \in Seq(Values)
<1>1. CASE \E l \in WritableLsns : s \in auxObsSnapshots[l]
  BY <1>1, OswTP!SMTT("r30") DEF TypeOK
<1>2. CASE \E w \in Writers : OswPend(w) /\ s = wMachineData[w] \o wPendingApply[w]
  BY <1>2, OswSeqConcat, OswTP!SMTT("r30") DEF TypeOK
<1>3. QED BY <1>1, <1>2, OswTP!SMTT("r30") DEF OswInTS

LEMMA OswAgreeRefl == \A s : OswAgree(s, s)
  BY OswTP!SMTT("r30") DEF OswAgree

LEMMA OswAgreeEmpty == \A s : OswAgree(s, <<>>) /\ OswAgree(<<>>, s)
  BY OswTP!SMTT("r30") DEF OswAgree

(***************************************************************************)
(* Initiation.                                                              *)
(***************************************************************************)
LEMMA OswInitInv == Init => OswInv
<1> SUFFICES ASSUME Init PROVE OswInv
  BY OswTP!SMTT("r30")
<1> USE OswLabels, OswValuesFacts
<1>1. TypeOK
  BY OswTP!SMTT("r30") DEF Init, TypeOK
<1>2. Cardinality(auxUsedValues) = 0
  BY OswFinEmpty, OswTP!SMTT("r30") DEF Init
<1>3. OswStoreInv
  BY <1>2, OswTP!SMTT("r30") DEF Init, OswStoreInv
<1>4. \A w \in Writers : OswWInv(w)
  BY <1>2, OswTP!SMTT("r30") DEF Init, OswWInv
<1>5. \A s : ~OswInTS(s)
  BY OswTP!SMTT("r30") DEF Init, OswInTS, OswPend
<1>6. OswAgreeInv
  BY <1>5, OswTP!SMTT("r30") DEF OswAgreeInv
<1>7. OswChunkInv
  BY <1>5, OswTP!SMTT("r30") DEF OswChunkInv
<1>8. QED BY <1>1, <1>3, <1>4, <1>6, <1>7, OswTP!SMTT("r30") DEF OswInv

(***************************************************************************)
(* Versions of AppendChunk and WriteSnapshot without TLC's @@ and :>.      *)
(***************************************************************************)
OswAppendNew(w, v) ==
  /\ wState[w] = READY
  /\ wPendingApply[w] = <<>>
  /\ v \notin auxUsedValues
  /\ wNextLsn[w] \notin DOMAIN chunk
  /\ chunk' = [x \in (DOMAIN chunk) \cup {wNextLsn[w]} |->
                 IF x \in DOMAIN chunk THEN chunk[x] ELSE v]
  /\ wNextLsn' = [wNextLsn EXCEPT ![w] = wNextLsn[w] + 1]
  /\ wPendingApply' = [wPendingApply EXCEPT ![w] = <<v>>]
  /\ wState' = [wState EXCEPT ![w] = VALIDATE]
  /\ auxUsedValues' = auxUsedValues \cup {v}
  /\ manifest' = manifest /\ snapshot' = snapshot
  /\ wMachineData' = wMachineData /\ wManifestVersion' = wManifestVersion
  /\ wSafeLsn' = wSafeLsn /\ wSnapshottedLsns' = wSnapshottedLsns
  /\ gcState' = gcState /\ gcWm' = gcWm /\ auxObsSnapshots' = auxObsSnapshots

OswAppendOld(w, v) ==
  /\ wState[w] = READY
  /\ wPendingApply[w] = <<>>
  /\ wNextLsn[w] \in DOMAIN chunk
  /\ wState' = [wState EXCEPT ![w] = CATCHUP_RECOVERY]
  /\ chunk' = chunk /\ wNextLsn' = wNextLsn /\ wPendingApply' = wPendingApply
  /\ auxUsedValues' = auxUsedValues
  /\ manifest' = manifest /\ snapshot' = snapshot
  /\ wMachineData' = wMachineData /\ wManifestVersion' = wManifestVersion
  /\ wSafeLsn' = wSafeLsn /\ wSnapshottedLsns' = wSnapshottedLsns
  /\ gcState' = gcState /\ gcWm' = gcWm /\ auxObsSnapshots' = auxObsSnapshots

OswWriteSnap(w) ==
  /\ wState[w] = READY
  /\ wPendingApply[w] = <<>>
  /\ wNextLsn[w] > 1
  /\ wNextLsn[w] - 1 \notin DOMAIN snapshot
  /\ snapshot' = [x \in (DOMAIN snapshot) \cup {wNextLsn[w] - 1} |->
                    IF x \in DOMAIN snapshot THEN snapshot[x] ELSE wMachineData[w]]
  /\ wState' = [wState EXCEPT ![w] = UPDATE_MANIFEST]
  /\ wSnapshottedLsns' = [wSnapshottedLsns EXCEPT ![w] =
                            wSnapshottedLsns[w] \cup {wNextLsn[w] - 1}]
  /\ chunk' = chunk /\ manifest' = manifest
  /\ wManifestVersion' = wManifestVersion /\ wSafeLsn' = wSafeLsn
  /\ wNextLsn' = wNextLsn /\ wMachineData' = wMachineData
  /\ wPendingApply' = wPendingApply
  /\ gcState' = gcState /\ gcWm' = gcWm
  /\ auxUsedValues' = auxUsedValues /\ auxObsSnapshots' = auxObsSnapshots

LEMMA OswAppendSplit ==
  ASSUME NEW w, NEW v, AppendChunk(w, v)
  PROVE  OswAppendNew(w, v) \/ OswAppendOld(w, v)
<1>1. chunk @@ (wNextLsn[w] :> v) =
        [x \in (DOMAIN chunk) \cup {wNextLsn[w]} |->
           IF x \in DOMAIN chunk THEN chunk[x] ELSE v]
  BY OswExtendOne, OswTP!Isa
<1>2. QED BY <1>1, OswTP!Zenon DEF AppendChunk, OswAppendNew, OswAppendOld, gcVars

LEMMA OswWriteSnapUnfold ==
  ASSUME NEW w, WriteSnapshot(w)
  PROVE  OswWriteSnap(w)
<1>1. snapshot @@ ((wNextLsn[w] - 1) :> wMachineData[w]) =
        [x \in (DOMAIN snapshot) \cup {wNextLsn[w] - 1} |->
           IF x \in DOMAIN snapshot THEN snapshot[x] ELSE wMachineData[w]]
  BY OswExtendOne, OswTP!Isa
<1>2. QED BY <1>1, OswTP!Zenon DEF WriteSnapshot, OswWriteSnap, gcVars, auxVars

(***************************************************************************)
(* Stuttering steps preserve the invariant.                                 *)
(***************************************************************************)
LEMMA OswStepStutter ==
  ASSUME OswInv, UNCHANGED vars
  PROVE  OswInv'
<1>1. /\ manifest' = manifest /\ chunk' = chunk /\ snapshot' = snapshot
      /\ wState' = wState /\ wManifestVersion' = wManifestVersion
      /\ wSafeLsn' = wSafeLsn /\ wNextLsn' = wNextLsn
      /\ wMachineData' = wMachineData /\ wSnapshottedLsns' = wSnapshottedLsns
      /\ wPendingApply' = wPendingApply /\ gcState' = gcState /\ gcWm' = gcWm
      /\ auxUsedValues' = auxUsedValues /\ auxObsSnapshots' = auxObsSnapshots
  BY OswTP!SMTT("r30") DEF vars, storeVars, writerVars, gcVars, auxVars
<1>2. TypeOK'
  BY <1>1, OswTP!SMTT("r30") DEF OswInv, TypeOK
<1>3. OswStoreInv'
  BY <1>1, OswTP!SMTT("r30") DEF OswInv, OswStoreInv
<1>4. \A w \in Writers : OswWInv(w)'
  BY <1>1, OswTP!SMTT("r30") DEF OswInv, OswWInv
<1>5. \A s : OswInTS(s)' <=> OswInTS(s)
  BY <1>1, OswTP!SMTT("r30") DEF OswInTS, OswPend, OswValid
<1>6. \A s : OswChunkOK(s)' <=> OswChunkOK(s)
  BY <1>1, OswTP!SMTT("r30") DEF OswChunkOK
<1>7. OswAgreeInv'
  BY <1>5, OswTP!SMTT("r30") DEF OswInv, OswAgreeInv
<1>8. OswChunkInv'
  BY <1>5, <1>6, OswTP!SMTT("r30") DEF OswInv, OswChunkInv
<1>9. QED BY <1>2, <1>3, <1>4, <1>7, <1>8, OswTP!SMTT("r30") DEF OswInv

(***************************************************************************)
(* SnapshotRecovery                                                         *)
(***************************************************************************)
LEMMA OswStepSnapRec ==
  ASSUME OswInv, NEW w0 \in Writers, SnapshotRecovery(w0)
  PROVE  OswInv'
<1> USE OswLabels, OswValuesFacts
<1>0. /\ TypeOK
      /\ OswStoreInv
      /\ \A w \in Writers : OswWInv(w)
      /\ OswAgreeInv
      /\ OswChunkInv
  BY OswTP!SMTT("r30") DEF OswInv
<1>1. /\ IsFiniteSet(auxUsedValues)
      /\ Cardinality(auxUsedValues) \in Nat
      /\ Cardinality(auxUsedValues) <= Cardinality(Values)
  BY <1>0, OswUsedFacts, OswTP!SMTT("r30")
<1> DEFINE sl == manifest.snapshotLsn
<1> DEFINE X == IF sl = 0 THEN <<>> ELSE snapshot[sl]
<1>2. /\ wState[w0] = SNAPSHOT_RECOVERY
      /\ wManifestVersion' = [wManifestVersion EXCEPT ![w0] = manifest.version]
      /\ wSafeLsn' = [wSafeLsn EXCEPT ![w0] = sl]
      /\ wNextLsn' = [wNextLsn EXCEPT ![w0] = sl + 1]
      /\ wMachineData' = [wMachineData EXCEPT ![w0] = X]
      /\ wPendingApply' = [wPendingApply EXCEPT ![w0] = <<>>]
      /\ wState' = [wState EXCEPT ![w0] = CATCHUP_RECOVERY]
      /\ manifest' = manifest /\ chunk' = chunk /\ snapshot' = snapshot
      /\ gcState' = gcState /\ gcWm' = gcWm
      /\ auxUsedValues' = auxUsedValues /\ auxObsSnapshots' = auxObsSnapshots
      /\ wSnapshottedLsns' = wSnapshottedLsns
  BY OswTP!SMTT("r30") DEF SnapshotRecovery, storeVars, gcVars, auxVars
<1>3. /\ sl \in Nat
      /\ sl <= Cardinality(auxUsedValues)
      /\ manifest.gcWatermark <= sl
      /\ X \in Seq(Values)
      /\ Len(X) = sl
      /\ sl # 0 => (sl \in WritableLsns /\ X \in auxObsSnapshots[sl])
  BY <1>0, OswTP!SMTT("r30") DEF TypeOK, OswStoreInv
<1>4. TypeOK'
  BY <1>0, <1>2, <1>3, OswTP!SMTT("r30") DEF TypeOK
<1>5. OswStoreInv'
  BY <1>0, <1>2, OswTP!SMTT("r30") DEF OswStoreInv
<1>6. \A w \in Writers : OswWInv(w)'
  <2> SUFFICES ASSUME NEW w \in Writers PROVE OswWInv(w)'
    BY OswTP!SMTT("r30")
  <2>1. CASE w = w0
    BY <1>0, <1>1, <1>2, <1>3, <2>1, OswTP!SMTT("r30") DEF OswWInv, TypeOK
  <2>2. CASE w # w0
    <3>1. OswWInv(w)
      BY <1>0, OswTP!SMTT("r30")
    <3>2. QED BY <3>1, <1>0, <1>2, <2>2, OswTP!SMTT("r30") DEF OswWInv, TypeOK
  <2>3. QED BY <2>1, <2>2, OswTP!SMTT("r30")
<1>7. \A s : OswInTS(s)' => OswInTS(s) \/ s = <<>>
  <2> SUFFICES ASSUME NEW s, OswInTS(s)' PROVE OswInTS(s) \/ s = <<>>
    BY OswTP!SMTT("r30")
  <2>1. CASE \E l \in WritableLsns : s \in auxObsSnapshots'[l]
    BY <1>2, <2>1, OswTP!SMTT("r30") DEF OswInTS
  <2>2. CASE \E w \in Writers : OswPend(w)' /\ s = wMachineData'[w] \o wPendingApply'[w]
    <3> SUFFICES ASSUME NEW w \in Writers, OswPend(w)',
                        s = wMachineData'[w] \o wPendingApply'[w]
                 PROVE  OswInTS(s) \/ s = <<>>
      BY <2>2, OswTP!SMTT("r30")
    <3>1. CASE w = w0
      <4>1. s = X
        BY <1>0, <1>2, <1>3, <3>1, OswSeqConcatEmpty, OswTP!SMTT("r30") DEF TypeOK
      <4>2. QED BY <4>1, <1>3, OswTP!SMTT("r30") DEF OswInTS
    <3>2. CASE w # w0
      <4>1. OswPend(w) /\ s = wMachineData[w] \o wPendingApply[w]
        BY <1>0, <1>2, <3>2, OswTP!SMTT("r30") DEF OswPend, OswValid, TypeOK
      <4>2. QED BY <4>1, OswTP!SMTT("r30") DEF OswInTS
    <3>3. QED BY <3>1, <3>2, OswTP!SMTT("r30")
  <2>3. QED BY <2>1, <2>2, OswTP!SMTT("r30") DEF OswInTS
<1>8. OswAgreeInv'
  BY <1>0, <1>7, OswAgreeEmpty, OswAgreeRefl, OswTP!SMTT("r30") DEF OswAgreeInv
<1>9. OswChunkInv'
  <2>1. \A s : OswChunkOK(s)' <=> OswChunkOK(s)
    BY <1>2, OswTP!SMTT("r30") DEF OswChunkOK
  <2>2. OswChunkOK(<<>>)
    BY OswTP!SMTT("r30") DEF OswChunkOK
  <2>3. QED BY <1>0, <1>7, <2>1, <2>2, OswTP!SMTT("r30") DEF OswChunkInv
<1>10. QED BY <1>4, <1>5, <1>6, <1>8, <1>9, OswTP!SMTT("r30") DEF OswInv

(***************************************************************************)
(* CatchupRecovery                                                          *)
(***************************************************************************)
LEMMA OswStepCatchup ==
  ASSUME OswInv, NEW w0 \in Writers, CatchupRecovery(w0)
  PROVE  OswInv'
<1> USE OswLabels, OswValuesFacts
<1>0. /\ TypeOK
      /\ OswStoreInv
      /\ \A w \in Writers : OswWInv(w)
      /\ OswAgreeInv
      /\ OswChunkInv
  BY OswTP!SMTT("r30") DEF OswInv
<1>1. /\ IsFiniteSet(auxUsedValues)
      /\ Cardinality(auxUsedValues) \in Nat
      /\ Cardinality(auxUsedValues) <= Cardinality(Values)
  BY <1>0, OswUsedFacts, OswTP!SMTT("r30")
<1> DEFINE n0 == wNextLsn[w0]
<1> DEFINE D0 == wMachineData[w0]
<1> DEFINE P0 == wPendingApply[w0]
<1> DEFINE rd == IF n0 \in DOMAIN chunk THEN chunk[n0] ELSE NIL
<1>2. /\ wState[w0] = CATCHUP_RECOVERY
      /\ manifest' = manifest /\ chunk' = chunk /\ snapshot' = snapshot
      /\ gcState' = gcState /\ gcWm' = gcWm
      /\ auxUsedValues' = auxUsedValues /\ auxObsSnapshots' = auxObsSnapshots
      /\ wMachineData' = wMachineData /\ wSafeLsn' = wSafeLsn
      /\ wSnapshottedLsns' = wSnapshottedLsns
      /\ wManifestVersion' = wManifestVersion
  BY OswTP!SMTT("r30") DEF CatchupRecovery, storeVars, gcVars, auxVars
<1>3. /\ n0 \in Nat /\ n0 >= 1
      /\ D0 \in Seq(Values) /\ P0 \in Seq(Values)
      /\ Len(D0) + Len(P0) = n0 - 1
      /\ wSafeLsn[w0] <= n0
      /\ wManifestVersion[w0] = manifest.version => manifest.gcWatermark < n0
  BY <1>0, <1>2, OswTP!SMTT("r30") DEF TypeOK, OswWInv
<1>4. CASE /\ rd # NIL
           /\ wPendingApply' = [wPendingApply EXCEPT ![w0] = Append(P0, rd)]
           /\ wNextLsn' = [wNextLsn EXCEPT ![w0] = n0 + 1]
           /\ wState' = wState
  <2>1. n0 \in DOMAIN chunk /\ rd = chunk[n0] /\ rd \in Values
    BY <1>0, <1>4, OswTP!SMTT("r30") DEF TypeOK
  <2>2. n0 <= Cardinality(auxUsedValues)
    BY <1>0, <2>1, OswTP!SMTT("r30") DEF OswStoreInv
  <2> DEFINE NS == D0 \o Append(P0, rd)
  <2>3. /\ NS \in Seq(Values)
        /\ Len(NS) = n0
        /\ \A i \in 1 .. (n0 - 1) : NS[i] = (D0 \o P0)[i]
        /\ NS[n0] = rd
        /\ D0 \o P0 \in Seq(Values)
        /\ Len(D0 \o P0) = n0 - 1
    <3>1. /\ NS \in Seq(Values)
          /\ Len(NS) = Len(D0) + Len(P0) + 1
          /\ \A i \in 1 .. (Len(D0) + Len(P0)) : NS[i] = (D0 \o P0)[i]
          /\ NS[Len(D0) + Len(P0) + 1] = rd
      BY <1>3, <2>1, OswSeqConcatAppend, OswTP!SMTT("r30")
    <3>2. D0 \o P0 \in Seq(Values) /\ Len(D0 \o P0) = Len(D0) + Len(P0)
      BY <1>3, OswSeqConcat, OswTP!SMTT("r30")
    <3>3. QED BY <3>1, <3>2, <1>3, OswTP!SMTT("r30")
  <2>4. TypeOK'
    BY <1>0, <1>2, <1>3, <1>4, <2>1, <2>3, OswTP!SMTT("r30") DEF TypeOK
  <2>5. OswStoreInv'
    BY <1>0, <1>2, OswTP!SMTT("r30") DEF OswStoreInv
  <2>6. \A w \in Writers : OswWInv(w)'
    <3> SUFFICES ASSUME NEW w \in Writers PROVE OswWInv(w)'
      BY OswTP!SMTT("r30")
    <3>1. CASE w = w0
      <4>1. Len(wMachineData'[w0]) + Len(wPendingApply'[w0]) = n0
        BY <1>0, <1>2, <1>3, <1>4, <2>1, OswTP!SMTT("r30") DEF TypeOK
      <4>2. QED BY <4>1, <1>0, <1>1, <1>2, <1>3, <1>4, <2>2, <3>1, OswTP!SMTT("r30") DEF OswWInv, TypeOK
    <3>2. CASE w # w0
      <4>1. OswWInv(w)
        BY <1>0, OswTP!SMTT("r30")
      <4>2. QED BY <4>1, <1>0, <1>2, <1>4, <3>2, OswTP!SMTT("r30") DEF OswWInv, TypeOK
    <3>3. QED BY <3>1, <3>2, OswTP!SMTT("r30")
  <2>7. \A s : OswInTS(s)' => OswInTS(s) \/ (OswPend(w0) /\ s = NS)
    <3> SUFFICES ASSUME NEW s, OswInTS(s)'
                 PROVE  OswInTS(s) \/ (OswPend(w0) /\ s = NS)
      BY OswTP!SMTT("r30")
    <3>1. CASE \E l \in WritableLsns : s \in auxObsSnapshots'[l]
      BY <1>2, <3>1, OswTP!SMTT("r30") DEF OswInTS
    <3>2. CASE \E w \in Writers : OswPend(w)' /\ s = wMachineData'[w] \o wPendingApply'[w]
      <4> SUFFICES ASSUME NEW w \in Writers, OswPend(w)',
                          s = wMachineData'[w] \o wPendingApply'[w]
                   PROVE  OswInTS(s) \/ (OswPend(w0) /\ s = NS)
        BY <3>2, OswTP!SMTT("r30")
      <4>1. CASE w = w0
        BY <1>0, <1>2, <1>4, <4>1, OswTP!SMTT("r30") DEF OswPend, OswValid, TypeOK
      <4>2. CASE w # w0
        <5>1. OswPend(w) /\ s = wMachineData[w] \o wPendingApply[w]
          BY <1>0, <1>2, <1>4, <4>2, OswTP!SMTT("r30") DEF OswPend, OswValid, TypeOK
        <5>2. QED BY <5>1, OswTP!SMTT("r30") DEF OswInTS
      <4>3. QED BY <4>1, <4>2, OswTP!SMTT("r30")
    <3>3. QED BY <3>1, <3>2, OswTP!SMTT("r30") DEF OswInTS
  <2>8. ASSUME OswPend(w0)
        PROVE  /\ \A t : OswInTS(t) => OswAgree(NS, t) /\ OswAgree(t, NS)
               /\ OswChunkOK(NS)
    <3>1. manifest.gcWatermark < n0
      BY <1>0, <1>3, <2>8, OswTP!SMTT("r30") DEF OswPend, OswValid, TypeOK
    <3>2. OswInTS(D0 \o P0)
      BY <2>8, OswTP!SMTT("r30") DEF OswInTS
    <3>3. OswChunkOK(D0 \o P0)
      BY <3>2, <1>0, OswTP!SMTT("r30") DEF OswChunkInv
    <3>4. \A t : OswInTS(t) => OswAgree(NS, t) /\ OswAgree(t, NS)
      <4> SUFFICES ASSUME NEW t, OswInTS(t)
                   PROVE  OswAgree(NS, t) /\ OswAgree(t, NS)
        BY OswTP!SMTT("r30")
      <4>1. t \in Seq(Values)
        BY <1>0, OswTSSeq, OswTP!SMTT("r30")
      <4>2. OswAgree(D0 \o P0, t) /\ OswAgree(t, D0 \o P0)
        BY <3>2, <1>0, OswTP!SMTT("r30") DEF OswAgreeInv
      <4>3. OswChunkOK(t)
        BY <1>0, OswTP!SMTT("r30") DEF OswChunkInv
      <4>4. n0 <= Len(t) => t[n0] = rd
        BY <4>1, <4>3, <3>1, <2>1, <1>3, OswTP!SMTT("r30") DEF OswChunkOK
      <4>5. QED BY <4>1, <4>2, <4>4, <2>3, <1>3, OswTP!SMTT("r30") DEF OswAgree
    <3>5. OswChunkOK(NS)
      BY <3>1, <3>3, <2>1, <2>3, <1>3, OswTP!SMTT("r30") DEF OswChunkOK
    <3>6. QED BY <3>4, <3>5, OswTP!SMTT("r30")
  <2>9. OswAgreeInv'
    BY <1>0, <2>7, <2>8, OswAgreeRefl, OswTP!SMTT("r30") DEF OswAgreeInv
  <2>10. OswChunkInv'
    <3>1. \A s : OswChunkOK(s)' <=> OswChunkOK(s)
      BY <1>2, OswTP!SMTT("r30") DEF OswChunkOK
    <3>2. QED BY <1>0, <2>7, <2>8, <3>1, OswTP!SMTT("r30") DEF OswChunkInv
  <2>11. QED BY <2>4, <2>5, <2>6, <2>9, <2>10, OswTP!SMTT("r30") DEF OswInv
<1>5. CASE /\ rd = NIL
           /\ wState' = [wState EXCEPT ![w0] = VALIDATE]
           /\ wNextLsn' = wNextLsn /\ wPendingApply' = wPendingApply
  <2>1. TypeOK'
    BY <1>0, <1>2, <1>5, OswTP!SMTT("r30") DEF TypeOK
  <2>2. OswStoreInv'
    BY <1>0, <1>2, OswTP!SMTT("r30") DEF OswStoreInv
  <2>3. \A w \in Writers : OswWInv(w)'
    <3> SUFFICES ASSUME NEW w \in Writers PROVE OswWInv(w)'
      BY OswTP!SMTT("r30")
    <3>1. OswWInv(w)
      BY <1>0, OswTP!SMTT("r30")
    <3>2. QED BY <3>1, <1>0, <1>2, <1>5, OswTP!SMTT("r30") DEF OswWInv, TypeOK
  <2>4. \A s : OswInTS(s)' => OswInTS(s)
    <3> SUFFICES ASSUME NEW s, OswInTS(s)' PROVE OswInTS(s)
      BY OswTP!SMTT("r30")
    <3>1. CASE \E l \in WritableLsns : s \in auxObsSnapshots'[l]
      BY <1>2, <3>1, OswTP!SMTT("r30") DEF OswInTS
    <3>2. CASE \E w \in Writers : OswPend(w)' /\ s = wMachineData'[w] \o wPendingApply'[w]
      <4> SUFFICES ASSUME NEW w \in Writers, OswPend(w)',
                          s = wMachineData'[w] \o wPendingApply'[w]
                   PROVE  OswInTS(s)
        BY <3>2, OswTP!SMTT("r30")
      <4>1. OswPend(w) /\ s = wMachineData[w] \o wPendingApply[w]
        BY <1>0, <1>2, <1>5, OswTP!SMTT("r30") DEF OswPend, OswValid, TypeOK
      <4>2. QED BY <4>1, OswTP!SMTT("r30") DEF OswInTS
    <3>3. QED BY <3>1, <3>2, OswTP!SMTT("r30") DEF OswInTS
  <2>5. OswAgreeInv'
    BY <1>0, <2>4, OswTP!SMTT("r30") DEF OswAgreeInv
  <2>6. OswChunkInv'
    <3>1. \A s : OswChunkOK(s)' <=> OswChunkOK(s)
      BY <1>2, OswTP!SMTT("r30") DEF OswChunkOK
    <3>2. QED BY <1>0, <2>4, <3>1, OswTP!SMTT("r30") DEF OswChunkInv
  <2>7. QED BY <2>1, <2>2, <2>3, <2>5, <2>6, OswTP!SMTT("r30") DEF OswInv
<1>6. QED BY <1>4, <1>5, OswTP!SMTT("r30") DEF CatchupRecovery

(***************************************************************************)
(* Validate                                                                 *)
(***************************************************************************)
LEMMA OswStepValidate ==
  ASSUME OswInv, NEW w0 \in Writers, Validate(w0)
  PROVE  OswInv'
<1> USE OswLabels, OswValuesFacts
<1>0. /\ TypeOK
      /\ OswStoreInv
      /\ \A w \in Writers : OswWInv(w)
      /\ OswAgreeInv
      /\ OswChunkInv
  BY OswTP!SMTT("r30") DEF OswInv
<1>1. /\ IsFiniteSet(auxUsedValues)
      /\ Cardinality(auxUsedValues) \in Nat
      /\ Cardinality(auxUsedValues) <= Cardinality(Values)
  BY <1>0, OswUsedFacts, OswTP!SMTT("r30")
<1> DEFINE n0 == wNextLsn[w0]
<1> DEFINE D0 == wMachineData[w0]
<1> DEFINE P0 == wPendingApply[w0]
<1>2. /\ wState[w0] = VALIDATE
      /\ manifest' = manifest /\ chunk' = chunk /\ snapshot' = snapshot
      /\ gcState' = gcState /\ gcWm' = gcWm
      /\ wNextLsn' = wNextLsn /\ wManifestVersion' = wManifestVersion
      /\ wSnapshottedLsns' = wSnapshottedLsns
  BY OswTP!SMTT("r30") DEF Validate, storeVars, gcVars
<1>3. /\ n0 \in Nat /\ n0 >= 1 /\ n0 - 1 \in WritableLsns
      /\ D0 \in Seq(Values) /\ P0 \in Seq(Values)
      /\ D0 \o P0 \in Seq(Values) /\ Len(D0 \o P0) = n0 - 1
      /\ wManifestVersion[w0] = manifest.version => manifest.gcWatermark < n0
  <2>1. /\ n0 \in Nat /\ n0 >= 1 /\ n0 <= Cardinality(auxUsedValues) + 1
        /\ D0 \in Seq(Values) /\ P0 \in Seq(Values)
        /\ Len(D0) + Len(P0) = n0 - 1
        /\ wManifestVersion[w0] = manifest.version => manifest.gcWatermark < n0
    BY <1>0, <1>2, OswTP!SMTT("r30") DEF TypeOK, OswWInv
  <2>2. D0 \o P0 \in Seq(Values) /\ Len(D0 \o P0) = Len(D0) + Len(P0)
    BY <2>1, OswSeqConcat, OswTP!SMTT("r30")
  <2>3. QED BY <2>1, <2>2, <1>1, OswTP!SMTT("r30")
<1>4. CASE /\ wManifestVersion[w0] # manifest.version
           /\ wSafeLsn[w0] <= manifest.gcWatermark
           /\ wState' = [wState EXCEPT ![w0] = SNAPSHOT_RECOVERY]
           /\ wPendingApply' = [wPendingApply EXCEPT ![w0] = <<>>]
           /\ wSafeLsn' = wSafeLsn /\ wMachineData' = wMachineData
           /\ auxUsedValues' = auxUsedValues /\ auxObsSnapshots' = auxObsSnapshots
  <2>1. TypeOK'
    BY <1>0, <1>2, <1>4, OswTP!SMTT("r30") DEF TypeOK
  <2>2. OswStoreInv'
    BY <1>0, <1>2, <1>4, OswTP!SMTT("r30") DEF OswStoreInv
  <2>3. \A w \in Writers : OswWInv(w)'
    <3> SUFFICES ASSUME NEW w \in Writers PROVE OswWInv(w)'
      BY OswTP!SMTT("r30")
    <3>1. OswWInv(w)
      BY <1>0, OswTP!SMTT("r30")
    <3>2. CASE w = w0
      BY <3>1, <3>2, <1>0, <1>2, <1>4, OswTP!SMTT("r30") DEF OswWInv, TypeOK
    <3>3. CASE w # w0
      BY <3>1, <3>3, <1>0, <1>2, <1>4, OswTP!SMTT("r30") DEF OswWInv, TypeOK
    <3>4. QED BY <3>2, <3>3, OswTP!SMTT("r30")
  <2>4. \A s : OswInTS(s)' => OswInTS(s)
    <3> SUFFICES ASSUME NEW s, OswInTS(s)' PROVE OswInTS(s)
      BY OswTP!SMTT("r30")
    <3>1. CASE \E l \in WritableLsns : s \in auxObsSnapshots'[l]
      BY <1>4, <3>1, OswTP!SMTT("r30") DEF OswInTS
    <3>2. CASE \E w \in Writers : OswPend(w)' /\ s = wMachineData'[w] \o wPendingApply'[w]
      <4> SUFFICES ASSUME NEW w \in Writers, OswPend(w)',
                          s = wMachineData'[w] \o wPendingApply'[w]
                   PROVE  OswInTS(s)
        BY <3>2, OswTP!SMTT("r30")
      <4>1. w # w0
        BY <1>0, <1>4, OswTP!SMTT("r30") DEF OswPend, TypeOK
      <4>2. OswPend(w) /\ s = wMachineData[w] \o wPendingApply[w]
        BY <4>1, <1>0, <1>2, <1>4, OswTP!SMTT("r30") DEF OswPend, OswValid, TypeOK
      <4>3. QED BY <4>2, OswTP!SMTT("r30") DEF OswInTS
    <3>3. QED BY <3>1, <3>2, OswTP!SMTT("r30") DEF OswInTS
  <2>5. OswAgreeInv'
    BY <1>0, <2>4, OswTP!SMTT("r30") DEF OswAgreeInv
  <2>6. OswChunkInv'
    <3>1. \A s : OswChunkOK(s)' <=> OswChunkOK(s)
      BY <1>2, OswTP!SMTT("r30") DEF OswChunkOK
    <3>2. QED BY <1>0, <2>4, <3>1, OswTP!SMTT("r30") DEF OswChunkInv
  <2>7. QED BY <2>1, <2>2, <2>3, <2>5, <2>6, OswTP!SMTT("r30") DEF OswInv
<1>5. CASE /\ ~(wManifestVersion[w0] # manifest.version /\ wSafeLsn[w0] <= manifest.gcWatermark)
           /\ wState' = [wState EXCEPT ![w0] = READY]
           /\ wSafeLsn' = [wSafeLsn EXCEPT ![w0] = n0]
           /\ wMachineData' = [wMachineData EXCEPT ![w0] = D0 \o P0]
           /\ wPendingApply' = [wPendingApply EXCEPT ![w0] = <<>>]
           /\ auxObsSnapshots' = [auxObsSnapshots EXCEPT ![n0 - 1] =
                                     auxObsSnapshots[n0 - 1] \cup {D0 \o P0}]
           /\ auxUsedValues' = auxUsedValues
  <2>0. OswPend(w0)
    BY <1>0, <1>2, <1>5, OswTP!SMTT("r30") DEF OswPend, OswValid, TypeOK
  <2>1. \A l \in WritableLsns :
           auxObsSnapshots'[l] = IF l = n0 - 1
                                 THEN auxObsSnapshots[l] \cup {D0 \o P0}
                                 ELSE auxObsSnapshots[l]
    BY <1>0, <1>5, OswTP!SMTT("r30") DEF OswStoreInv
  <2>2. \A w \in Writers : wNextLsn[w] - 1 \in WritableLsns
    BY <1>0, <1>1, OswTP!SMTT("r30") DEF OswWInv, TypeOK
  <2>3. TypeOK'
    BY <1>0, <1>2, <1>3, <1>5, <2>1, OswTP!SMTT("r30") DEF TypeOK
  <2>4. OswStoreInv'
    BY <1>0, <1>2, <1>3, <1>5, <2>1, OswTP!SMTT("r30") DEF OswStoreInv, TypeOK
  <2>5. \A w \in Writers : OswWInv(w)'
    <3> SUFFICES ASSUME NEW w \in Writers PROVE OswWInv(w)'
      BY OswTP!SMTT("r30")
    <3>1. OswWInv(w)
      BY <1>0, OswTP!SMTT("r30")
    <3>2. CASE w = w0
      BY <3>1, <3>2, <1>0, <1>2, <1>3, <1>5, <2>1, OswTP!SMTT("r30") DEF OswWInv, TypeOK
    <3>3. CASE w # w0
      BY <3>1, <3>3, <1>0, <1>2, <1>5, <2>1, <2>2, OswTP!SMTT("r30") DEF OswWInv, TypeOK
    <3>4. QED BY <3>2, <3>3, OswTP!SMTT("r30")
  <2>6. \A s : OswInTS(s)' => OswInTS(s)
    <3> SUFFICES ASSUME NEW s, OswInTS(s)' PROVE OswInTS(s)
      BY OswTP!SMTT("r30")
    <3>1. CASE \E l \in WritableLsns : s \in auxObsSnapshots'[l]
      <4>1. PICK l \in WritableLsns : s \in auxObsSnapshots'[l]
        BY <3>1, OswTP!SMTT("r30")
      <4>2. s \in auxObsSnapshots[l] \/ s = D0 \o P0
        BY <4>1, <2>1, OswTP!SMTT("r30")
      <4>3. CASE s \in auxObsSnapshots[l]
        BY <4>3, OswTP!SMTT("r30") DEF OswInTS
      <4>4. CASE s = D0 \o P0
        BY <4>4, <2>0, OswTP!SMTT("r30") DEF OswInTS
      <4>5. QED BY <4>2, <4>3, <4>4, OswTP!SMTT("r30")
    <3>2. CASE \E w \in Writers : OswPend(w)' /\ s = wMachineData'[w] \o wPendingApply'[w]
      <4> SUFFICES ASSUME NEW w \in Writers, OswPend(w)',
                          s = wMachineData'[w] \o wPendingApply'[w]
                   PROVE  OswInTS(s)
        BY <3>2, OswTP!SMTT("r30")
      <4>1. w # w0
        BY <1>0, <1>5, OswTP!SMTT("r30") DEF OswPend, TypeOK
      <4>2. OswPend(w) /\ s = wMachineData[w] \o wPendingApply[w]
        BY <4>1, <1>0, <1>2, <1>5, OswTP!SMTT("r30") DEF OswPend, OswValid, TypeOK
      <4>3. QED BY <4>2, OswTP!SMTT("r30") DEF OswInTS
    <3>3. QED BY <3>1, <3>2, OswTP!SMTT("r30") DEF OswInTS
  <2>7. OswAgreeInv'
    BY <1>0, <2>6, OswTP!SMTT("r30") DEF OswAgreeInv
  <2>8. OswChunkInv'
    <3>1. \A s : OswChunkOK(s)' <=> OswChunkOK(s)
      BY <1>2, OswTP!SMTT("r30") DEF OswChunkOK
    <3>2. QED BY <1>0, <2>6, <3>1, OswTP!SMTT("r30") DEF OswChunkInv
  <2>9. QED BY <2>3, <2>4, <2>5, <2>7, <2>8, OswTP!SMTT("r30") DEF OswInv
<1>6. QED BY <1>4, <1>5, OswTP!SMTT("r30") DEF Validate, ObserveSnapshot, auxVars

(***************************************************************************)
(* AppendChunk                                                              *)
(***************************************************************************)
LEMMA OswStepAppendNew ==
  ASSUME OswInv, NEW w0 \in Writers, NEW v \in Values, OswAppendNew(w0, v)
  PROVE  OswInv'
<1> USE OswLabels, OswValuesFacts
<1>0. /\ TypeOK
      /\ OswStoreInv
      /\ \A w \in Writers : OswWInv(w)
      /\ OswAgreeInv
      /\ OswChunkInv
  BY OswTP!SMTT("r30") DEF OswInv
<1>1. /\ IsFiniteSet(auxUsedValues)
      /\ Cardinality(auxUsedValues) \in Nat
      /\ Cardinality(auxUsedValues) <= Cardinality(Values)
  BY <1>0, OswUsedFacts, OswTP!SMTT("r30")
<1> DEFINE n0 == wNextLsn[w0]
<1> DEFINE D0 == wMachineData[w0]
<1> DEFINE NS == D0 \o <<v>>
<1> DEFINE cu == Cardinality(auxUsedValues)
<1>2. /\ wState[w0] = READY
      /\ wPendingApply[w0] = <<>>
      /\ v \notin auxUsedValues
      /\ n0 \notin DOMAIN chunk
      /\ chunk' = [x \in (DOMAIN chunk) \cup {n0} |->
                     IF x \in DOMAIN chunk THEN chunk[x] ELSE v]
      /\ wNextLsn' = [wNextLsn EXCEPT ![w0] = n0 + 1]
      /\ wPendingApply' = [wPendingApply EXCEPT ![w0] = <<v>>]
      /\ wState' = [wState EXCEPT ![w0] = VALIDATE]
      /\ auxUsedValues' = auxUsedValues \cup {v}
      /\ manifest' = manifest /\ snapshot' = snapshot
      /\ wMachineData' = wMachineData /\ wManifestVersion' = wManifestVersion
      /\ wSafeLsn' = wSafeLsn /\ wSnapshottedLsns' = wSnapshottedLsns
      /\ gcState' = gcState /\ gcWm' = gcWm /\ auxObsSnapshots' = auxObsSnapshots
  BY OswTP!SMTT("r30") DEF OswAppendNew
<1>3. /\ IsFiniteSet(auxUsedValues')
      /\ Cardinality(auxUsedValues') = cu + 1
  BY <1>1, <1>2, OswFinAdd, OswTP!SMTT("r30")
<1>4. cu < Cardinality(Values)
  <2>1. cu # Cardinality(Values)
    BY <1>0, <1>2, OswFinSubset, FiniteDomains, OswTP!SMTT("r30") DEF TypeOK
  <2>2. QED BY <1>1, <2>1, OswTP!SMTT("r30")
<1>5. /\ n0 \in Nat /\ n0 >= 1 /\ n0 <= cu + 1
      /\ n0 \in WritableLsns /\ n0 - 1 \in WritableLsns
      /\ D0 \in Seq(Values) /\ Len(D0) = n0 - 1
      /\ D0 \in auxObsSnapshots[n0 - 1]
      /\ wSafeLsn[w0] <= n0
      /\ wManifestVersion[w0] = manifest.version => manifest.gcWatermark < n0
  BY <1>0, <1>1, <1>2, <1>4, OswTP!SMTT("r30") DEF TypeOK, OswWInv
<1>6. /\ NS \in Seq(Values) /\ Len(NS) = n0
      /\ \A i \in 1 .. (n0 - 1) : NS[i] = D0[i]
      /\ NS[n0] = v
  BY <1>5, OswSeqConcatSingle, OswTP!SMTT("r30")
<1>7. /\ DOMAIN chunk' = DOMAIN chunk \cup {n0}
      /\ chunk'[n0] = v
      /\ \A x \in DOMAIN chunk : chunk'[x] = chunk[x]
  BY <1>2, OswTP!SMTT("r30")
<1>8. TypeOK'
  BY <1>0, <1>2, <1>5, <1>7, OswTP!SMTT("r30") DEF TypeOK
<1>9. OswStoreInv'
  <2>1. \A l \in DOMAIN chunk' : 1 <= l /\ l <= Cardinality(auxUsedValues')
    <3> SUFFICES ASSUME NEW l \in DOMAIN chunk'
                 PROVE  1 <= l /\ l <= Cardinality(auxUsedValues')
      BY OswTP!SMTT("r30")
    <3>1. CASE l = n0
      BY <3>1, <1>3, <1>5, OswTP!SMTT("r30")
    <3>2. CASE l # n0
      <4>1. l \in DOMAIN chunk
        BY <3>2, <1>7, OswTP!SMTT("r30")
      <4>2. 1 <= l /\ l <= cu
        BY <4>1, <1>0, OswTP!SMTT("r30") DEF OswStoreInv
      <4>3. QED BY <4>1, <4>2, <1>1, <1>3, <1>0, OswTP!SMTT("r30") DEF TypeOK
    <3>3. QED BY <3>1, <3>2, OswTP!SMTT("r30")
  <2>2. manifest.snapshotLsn <= Cardinality(auxUsedValues')
    BY <1>0, <1>1, <1>3, OswTP!SMTT("r30") DEF OswStoreInv, TypeOK
  <2>3. QED BY <2>1, <2>2, <1>0, <1>2, OswTP!SMTT("r30") DEF OswStoreInv
<1>10. \A w \in Writers : OswWInv(w)'
  <2> SUFFICES ASSUME NEW w \in Writers PROVE OswWInv(w)'
    BY OswTP!SMTT("r30")
  <2>1. CASE w = w0
    <3>1. Len(wMachineData'[w0]) + Len(wPendingApply'[w0]) = n0
      BY <1>0, <1>2, <1>5, OswTP!SMTT("r30") DEF TypeOK
    <3>2. QED BY <3>1, <1>0, <1>1, <1>2, <1>3, <1>5, <2>1, OswTP!SMTT("r30") DEF OswWInv, TypeOK
  <2>2. CASE w # w0
    <3>1. OswWInv(w)
      BY <1>0, OswTP!SMTT("r30")
    <3>2. QED BY <3>1, <1>0, <1>1, <1>2, <1>3, <2>2, OswTP!SMTT("r30") DEF OswWInv, TypeOK
  <2>3. QED BY <2>1, <2>2, OswTP!SMTT("r30")
<1>11. \A s : OswInTS(s)' => OswInTS(s) \/ (OswValid(w0) /\ s = NS)
  <2> SUFFICES ASSUME NEW s, OswInTS(s)'
               PROVE  OswInTS(s) \/ (OswValid(w0) /\ s = NS)
    BY OswTP!SMTT("r30")
  <2>1. CASE \E l \in WritableLsns : s \in auxObsSnapshots'[l]
    BY <1>2, <2>1, OswTP!SMTT("r30") DEF OswInTS
  <2>2. CASE \E w \in Writers : OswPend(w)' /\ s = wMachineData'[w] \o wPendingApply'[w]
    <3> SUFFICES ASSUME NEW w \in Writers, OswPend(w)',
                        s = wMachineData'[w] \o wPendingApply'[w]
                 PROVE  OswInTS(s) \/ (OswValid(w0) /\ s = NS)
      BY <2>2, OswTP!SMTT("r30")
    <3>1. CASE w = w0
      BY <1>0, <1>2, <3>1, OswTP!SMTT("r30") DEF OswPend, OswValid, TypeOK
    <3>2. CASE w # w0
      <4>1. OswPend(w) /\ s = wMachineData[w] \o wPendingApply[w]
        BY <1>0, <1>2, <3>2, OswTP!SMTT("r30") DEF OswPend, OswValid, TypeOK
      <4>2. QED BY <4>1, OswTP!SMTT("r30") DEF OswInTS
    <3>3. QED BY <3>1, <3>2, OswTP!SMTT("r30")
  <2>3. QED BY <2>1, <2>2, OswTP!SMTT("r30") DEF OswInTS
<1>12. ASSUME OswValid(w0)
       PROVE  /\ \A t : OswInTS(t) => OswAgree(NS, t) /\ OswAgree(t, NS)
              /\ \A u : u = NS => OswChunkOK(u)'
  <2>1. manifest.gcWatermark < n0
    BY <1>0, <1>5, <1>12, OswTP!SMTT("r30") DEF OswValid, TypeOK
  <2>2. OswInTS(D0)
    BY <1>5, OswTP!SMTT("r30") DEF OswInTS
  <2>3. OswChunkOK(D0)
    BY <2>2, <1>0, OswTP!SMTT("r30") DEF OswChunkInv
  <2>4. \A t : OswInTS(t) => OswAgree(NS, t) /\ OswAgree(t, NS)
    <3> SUFFICES ASSUME NEW t, OswInTS(t)
                 PROVE  OswAgree(NS, t) /\ OswAgree(t, NS)
      BY OswTP!SMTT("r30")
    <3>1. t \in Seq(Values)
      BY <1>0, OswTSSeq, OswTP!SMTT("r30")
    <3>2. OswAgree(D0, t) /\ OswAgree(t, D0)
      BY <2>2, <1>0, OswTP!SMTT("r30") DEF OswAgreeInv
    <3>3. OswChunkOK(t)
      BY <1>0, OswTP!SMTT("r30") DEF OswChunkInv
    <3>4. Len(t) <= n0 - 1
      BY <3>1, <3>3, <2>1, <1>2, <1>5, OswTP!SMTT("r30") DEF OswChunkOK
    <3>5. QED BY <3>1, <3>2, <3>4, <1>5, <1>6, OswTP!SMTT("r30") DEF OswAgree
  <2>5. \A u : u = NS => OswChunkOK(u)'
    BY <2>1, <2>3, <1>2, <1>5, <1>6, <1>7, OswTP!SMTT("r30") DEF OswChunkOK
  <2>6. QED BY <2>4, <2>5, OswTP!SMTT("r30")
<1>13. OswAgreeInv'
  BY <1>0, <1>11, <1>12, OswAgreeRefl, OswTP!SMTT("r30") DEF OswAgreeInv
<1>14. OswChunkInv'
  <2>1. \A s : OswChunkOK(s) => OswChunkOK(s)'
    BY <1>2, <1>7, OswTP!SMTT("r30") DEF OswChunkOK
  <2>2. QED BY <1>0, <1>11, <1>12, <2>1, OswTP!SMTT("r30") DEF OswChunkInv
<1>15. QED BY <1>8, <1>9, <1>10, <1>13, <1>14, OswTP!SMTT("r30") DEF OswInv

LEMMA OswStepAppendOld ==
  ASSUME OswInv, NEW w0 \in Writers, NEW v \in Values, OswAppendOld(w0, v)
  PROVE  OswInv'
<1> USE OswLabels, OswValuesFacts
<1>0. /\ TypeOK
      /\ OswStoreInv
      /\ \A w \in Writers : OswWInv(w)
      /\ OswAgreeInv
      /\ OswChunkInv
  BY OswTP!SMTT("r30") DEF OswInv
<1>1. /\ IsFiniteSet(auxUsedValues)
      /\ Cardinality(auxUsedValues) \in Nat
      /\ Cardinality(auxUsedValues) <= Cardinality(Values)
  BY <1>0, OswUsedFacts, OswTP!SMTT("r30")
<1> DEFINE n0 == wNextLsn[w0]
<1> DEFINE D0 == wMachineData[w0]
<1>2. /\ wState[w0] = READY
      /\ wPendingApply[w0] = <<>>
      /\ n0 \in DOMAIN chunk
      /\ wState' = [wState EXCEPT ![w0] = CATCHUP_RECOVERY]
      /\ chunk' = chunk /\ wNextLsn' = wNextLsn /\ wPendingApply' = wPendingApply
      /\ auxUsedValues' = auxUsedValues
      /\ manifest' = manifest /\ snapshot' = snapshot
      /\ wMachineData' = wMachineData /\ wManifestVersion' = wManifestVersion
      /\ wSafeLsn' = wSafeLsn /\ wSnapshottedLsns' = wSnapshottedLsns
      /\ gcState' = gcState /\ gcWm' = gcWm /\ auxObsSnapshots' = auxObsSnapshots
  BY OswTP!SMTT("r30") DEF OswAppendOld
<1>3. /\ n0 \in Nat /\ n0 >= 1 /\ n0 - 1 \in WritableLsns
      /\ D0 \in Seq(Values) /\ Len(D0) = n0 - 1
      /\ D0 \in auxObsSnapshots[n0 - 1]
      /\ D0 \o wPendingApply[w0] = D0
  BY <1>0, <1>1, <1>2, OswSeqConcatEmpty, OswTP!SMTT("r30") DEF TypeOK, OswWInv
<1>4. TypeOK'
  BY <1>0, <1>2, OswTP!SMTT("r30") DEF TypeOK
<1>5. OswStoreInv'
  BY <1>0, <1>2, OswTP!SMTT("r30") DEF OswStoreInv
<1>6. \A w \in Writers : OswWInv(w)'
  <2> SUFFICES ASSUME NEW w \in Writers PROVE OswWInv(w)'
    BY OswTP!SMTT("r30")
  <2>1. OswWInv(w)
    BY <1>0, OswTP!SMTT("r30")
  <2>2. CASE w = w0
    BY <2>1, <2>2, <1>0, <1>2, <1>3, OswTP!SMTT("r30") DEF OswWInv, TypeOK
  <2>3. CASE w # w0
    BY <2>1, <2>3, <1>0, <1>2, OswTP!SMTT("r30") DEF OswWInv, TypeOK
  <2>4. QED BY <2>2, <2>3, OswTP!SMTT("r30")
<1>7. \A s : OswInTS(s)' => OswInTS(s)
  <2> SUFFICES ASSUME NEW s, OswInTS(s)' PROVE OswInTS(s)
    BY OswTP!SMTT("r30")
  <2>1. CASE \E l \in WritableLsns : s \in auxObsSnapshots'[l]
    BY <1>2, <2>1, OswTP!SMTT("r30") DEF OswInTS
  <2>2. CASE \E w \in Writers : OswPend(w)' /\ s = wMachineData'[w] \o wPendingApply'[w]
    <3> SUFFICES ASSUME NEW w \in Writers, OswPend(w)',
                        s = wMachineData'[w] \o wPendingApply'[w]
                 PROVE  OswInTS(s)
      BY <2>2, OswTP!SMTT("r30")
    <3>1. CASE w = w0
      <4>1. s = D0
        BY <1>2, <1>3, <3>1, OswTP!SMTT("r30")
      <4>2. QED BY <4>1, <1>3, OswTP!SMTT("r30") DEF OswInTS
    <3>2. CASE w # w0
      <4>1. OswPend(w) /\ s = wMachineData[w] \o wPendingApply[w]
        BY <1>0, <1>2, <3>2, OswTP!SMTT("r30") DEF OswPend, OswValid, TypeOK
      <4>2. QED BY <4>1, OswTP!SMTT("r30") DEF OswInTS
    <3>3. QED BY <3>1, <3>2, OswTP!SMTT("r30")
  <2>3. QED BY <2>1, <2>2, OswTP!SMTT("r30") DEF OswInTS
<1>8. OswAgreeInv'
  BY <1>0, <1>7, OswTP!SMTT("r30") DEF OswAgreeInv
<1>9. OswChunkInv'
  <2>1. \A s : OswChunkOK(s)' <=> OswChunkOK(s)
    BY <1>2, OswTP!SMTT("r30") DEF OswChunkOK
  <2>2. QED BY <1>0, <1>7, <2>1, OswTP!SMTT("r30") DEF OswChunkInv
<1>10. QED BY <1>4, <1>5, <1>6, <1>8, <1>9, OswTP!SMTT("r30") DEF OswInv

LEMMA OswStepAppend ==
  ASSUME OswInv, NEW w0 \in Writers, NEW v \in Values, AppendChunk(w0, v)
  PROVE  OswInv'
<1>1. OswAppendNew(w0, v) \/ OswAppendOld(w0, v)
  BY OswAppendSplit, OswTP!SMTT("r30")
<1>2. CASE OswAppendNew(w0, v)
  BY <1>2, OswStepAppendNew, OswTP!SMTT("r30")
<1>3. CASE OswAppendOld(w0, v)
  BY <1>3, OswStepAppendOld, OswTP!SMTT("r30")
<1>4. QED BY <1>1, <1>2, <1>3, OswTP!SMTT("r30")

(***************************************************************************)
(* WriteSnapshot                                                            *)
(***************************************************************************)
LEMMA OswStepWriteSnap0 ==
  ASSUME OswInv, NEW w0 \in Writers, OswWriteSnap(w0)
  PROVE  OswInv'
<1> USE OswLabels, OswValuesFacts
<1>0. /\ TypeOK
      /\ OswStoreInv
      /\ \A w \in Writers : OswWInv(w)
      /\ OswAgreeInv
      /\ OswChunkInv
  BY OswTP!SMTT("r30") DEF OswInv
<1>1. /\ IsFiniteSet(auxUsedValues)
      /\ Cardinality(auxUsedValues) \in Nat
      /\ Cardinality(auxUsedValues) <= Cardinality(Values)
  BY <1>0, OswUsedFacts, OswTP!SMTT("r30")
<1> DEFINE n0 == wNextLsn[w0]
<1> DEFINE D0 == wMachineData[w0]
<1> DEFINE oswL == n0 - 1
<1>2. /\ wState[w0] = READY
      /\ wPendingApply[w0] = <<>>
      /\ n0 > 1
      /\ oswL \notin DOMAIN snapshot
      /\ snapshot' = [x \in (DOMAIN snapshot) \cup {oswL} |->
                        IF x \in DOMAIN snapshot THEN snapshot[x] ELSE D0]
      /\ wState' = [wState EXCEPT ![w0] = UPDATE_MANIFEST]
      /\ wSnapshottedLsns' = [wSnapshottedLsns EXCEPT ![w0] =
                                wSnapshottedLsns[w0] \cup {oswL}]
      /\ chunk' = chunk /\ manifest' = manifest
      /\ wManifestVersion' = wManifestVersion /\ wSafeLsn' = wSafeLsn
      /\ wNextLsn' = wNextLsn /\ wMachineData' = wMachineData
      /\ wPendingApply' = wPendingApply
      /\ gcState' = gcState /\ gcWm' = gcWm
      /\ auxUsedValues' = auxUsedValues /\ auxObsSnapshots' = auxObsSnapshots
  BY OswTP!SMTT("r30") DEF OswWriteSnap
<1>3. /\ n0 \in Nat /\ oswL \in WritableLsns /\ oswL >= 1
      /\ D0 \in Seq(Values) /\ Len(D0) = oswL
      /\ D0 \in auxObsSnapshots[oswL]
  BY <1>0, <1>1, <1>2, OswTP!SMTT("r30") DEF TypeOK, OswWInv
<1>4. /\ DOMAIN snapshot' = DOMAIN snapshot \cup {oswL}
      /\ snapshot'[oswL] = D0
      /\ \A x \in DOMAIN snapshot : snapshot'[x] = snapshot[x]
  BY <1>2, OswTP!SMTT("r30")
<1>5. TypeOK'
  BY <1>0, <1>2, <1>3, <1>4, OswTP!SMTT("r30") DEF TypeOK
<1>6. OswStoreInv'
  BY <1>0, <1>2, <1>3, <1>4, OswTP!SMTT("r30") DEF OswStoreInv
<1>7. \A w \in Writers : OswWInv(w)'
  <2> SUFFICES ASSUME NEW w \in Writers PROVE OswWInv(w)'
    BY OswTP!SMTT("r30")
  <2>1. OswWInv(w)
    BY <1>0, OswTP!SMTT("r30")
  <2>2. CASE w = w0
    BY <2>1, <2>2, <1>0, <1>2, <1>3, <1>4, OswTP!SMTT("r30") DEF OswWInv, TypeOK
  <2>3. CASE w # w0
    BY <2>1, <2>3, <1>0, <1>2, <1>4, OswTP!SMTT("r30") DEF OswWInv, TypeOK
  <2>4. QED BY <2>2, <2>3, OswTP!SMTT("r30")
<1>8. \A s : OswInTS(s)' => OswInTS(s)
  <2> SUFFICES ASSUME NEW s, OswInTS(s)' PROVE OswInTS(s)
    BY OswTP!SMTT("r30")
  <2>1. CASE \E l \in WritableLsns : s \in auxObsSnapshots'[l]
    BY <1>2, <2>1, OswTP!SMTT("r30") DEF OswInTS
  <2>2. CASE \E w \in Writers : OswPend(w)' /\ s = wMachineData'[w] \o wPendingApply'[w]
    <3> SUFFICES ASSUME NEW w \in Writers, OswPend(w)',
                        s = wMachineData'[w] \o wPendingApply'[w]
                 PROVE  OswInTS(s)
      BY <2>2, OswTP!SMTT("r30")
    <3>1. w # w0
      BY <1>0, <1>2, OswTP!SMTT("r30") DEF OswPend, TypeOK
    <3>2. OswPend(w) /\ s = wMachineData[w] \o wPendingApply[w]
      BY <3>1, <1>0, <1>2, OswTP!SMTT("r30") DEF OswPend, OswValid, TypeOK
    <3>3. QED BY <3>2, OswTP!SMTT("r30") DEF OswInTS
  <2>3. QED BY <2>1, <2>2, OswTP!SMTT("r30") DEF OswInTS
<1>9. OswAgreeInv'
  BY <1>0, <1>8, OswTP!SMTT("r30") DEF OswAgreeInv
<1>10. OswChunkInv'
  <2>1. \A s : OswChunkOK(s)' <=> OswChunkOK(s)
    BY <1>2, OswTP!SMTT("r30") DEF OswChunkOK
  <2>2. QED BY <1>0, <1>8, <2>1, OswTP!SMTT("r30") DEF OswChunkInv
<1>11. QED BY <1>5, <1>6, <1>7, <1>9, <1>10, OswTP!SMTT("r30") DEF OswInv

LEMMA OswStepWriteSnap ==
  ASSUME OswInv, NEW w0 \in Writers, WriteSnapshot(w0)
  PROVE  OswInv'
BY OswWriteSnapUnfold, OswStepWriteSnap0, OswTP!SMTT("r30")

(***************************************************************************)
(* UpdateManifest                                                           *)
(***************************************************************************)
LEMMA OswStepUpdate ==
  ASSUME OswInv, NEW w0 \in Writers, UpdateManifest(w0)
  PROVE  OswInv'
<1> USE OswLabels, OswValuesFacts
<1>0. /\ TypeOK
      /\ OswStoreInv
      /\ \A w \in Writers : OswWInv(w)
      /\ OswAgreeInv
      /\ OswChunkInv
  BY OswTP!SMTT("r30") DEF OswInv
<1>1. /\ IsFiniteSet(auxUsedValues)
      /\ Cardinality(auxUsedValues) \in Nat
      /\ Cardinality(auxUsedValues) <= Cardinality(Values)
  BY <1>0, OswUsedFacts, OswTP!SMTT("r30")
<1> DEFINE n0 == wNextLsn[w0]
<1> DEFINE oswL == n0 - 1
<1>2. /\ wState[w0] = UPDATE_MANIFEST
      /\ wState' = [wState EXCEPT ![w0] = READY]
      /\ snapshot' = snapshot /\ chunk' = chunk
      /\ wSafeLsn' = wSafeLsn /\ wNextLsn' = wNextLsn
      /\ wManifestVersion' = wManifestVersion
      /\ wMachineData' = wMachineData /\ wSnapshottedLsns' = wSnapshottedLsns
      /\ wPendingApply' = wPendingApply
      /\ gcState' = gcState /\ gcWm' = gcWm
      /\ auxUsedValues' = auxUsedValues /\ auxObsSnapshots' = auxObsSnapshots
      /\ IF manifest.snapshotLsn < oswL
         THEN manifest' = [manifest EXCEPT !.snapshotLsn = oswL,
                                           !.version = manifest.version + 1]
         ELSE manifest' = manifest
  BY OswTP!SMTT("r30") DEF UpdateManifest, gcVars, auxVars
<1>3. /\ n0 \in Nat /\ n0 >= 1 /\ oswL <= Cardinality(auxUsedValues)
      /\ (oswL \in DOMAIN snapshot \/ oswL <= manifest.snapshotLsn)
  BY <1>0, <1>1, <1>2, OswTP!SMTT("r30") DEF TypeOK, OswWInv
<1>4. /\ manifest' \in [snapshotLsn : Nat, gcWatermark : Nat, version : Nat]
      /\ manifest'.gcWatermark = manifest.gcWatermark
      /\ manifest'.version = manifest.version \/ manifest'.version = manifest.version + 1
      /\ manifest'.version = manifest.version => manifest'.snapshotLsn = manifest.snapshotLsn
      /\ manifest'.snapshotLsn >= manifest.snapshotLsn
      /\ \/ manifest'.snapshotLsn = manifest.snapshotLsn
         \/ (manifest'.snapshotLsn = oswL /\ oswL \in DOMAIN snapshot)
      /\ manifest'.snapshotLsn <= Cardinality(auxUsedValues)
  <2>1. CASE manifest.snapshotLsn < oswL
    BY <2>1, <1>0, <1>2, <1>3, OswTP!SMTT("r30") DEF TypeOK, OswStoreInv
  <2>2. CASE ~(manifest.snapshotLsn < oswL)
    BY <2>2, <1>0, <1>2, <1>3, OswTP!SMTT("r30") DEF TypeOK, OswStoreInv
  <2>3. QED BY <2>1, <2>2, OswTP!SMTT("r30")
<1>5. TypeOK'
  BY <1>0, <1>2, <1>4, OswTP!SMTT("r30") DEF TypeOK
<1>6. OswStoreInv'
  BY <1>0, <1>2, <1>4, OswTP!SMTT("r30") DEF OswStoreInv, TypeOK
<1>7. \A w \in Writers : OswWInv(w)'
  <2> SUFFICES ASSUME NEW w \in Writers PROVE OswWInv(w)'
    BY OswTP!SMTT("r30")
  <2>1. OswWInv(w)
    BY <1>0, OswTP!SMTT("r30")
  <2>2. CASE w = w0
    BY <2>1, <2>2, <1>0, <1>2, <1>4, OswTP!SMTT("r30") DEF OswWInv, TypeOK
  <2>3. CASE w # w0
    BY <2>1, <2>3, <1>0, <1>2, <1>4, OswTP!SMTT("r30") DEF OswWInv, TypeOK
  <2>4. QED BY <2>2, <2>3, OswTP!SMTT("r30")
<1>8. \A s : OswInTS(s)' => OswInTS(s)
  <2> SUFFICES ASSUME NEW s, OswInTS(s)' PROVE OswInTS(s)
    BY OswTP!SMTT("r30")
  <2>1. CASE \E l \in WritableLsns : s \in auxObsSnapshots'[l]
    BY <1>2, <2>1, OswTP!SMTT("r30") DEF OswInTS
  <2>2. CASE \E w \in Writers : OswPend(w)' /\ s = wMachineData'[w] \o wPendingApply'[w]
    <3> SUFFICES ASSUME NEW w \in Writers, OswPend(w)',
                        s = wMachineData'[w] \o wPendingApply'[w]
                 PROVE  OswInTS(s)
      BY <2>2, OswTP!SMTT("r30")
    <3>1. w # w0
      BY <1>0, <1>2, OswTP!SMTT("r30") DEF OswPend, TypeOK
    <3>2. OswWInv(w)
      BY <1>0, OswTP!SMTT("r30")
    <3>3. OswPend(w) /\ s = wMachineData[w] \o wPendingApply[w]
      BY <3>1, <3>2, <1>0, <1>2, <1>4, OswTP!SMTT("r30") DEF OswPend, OswValid, OswWInv, TypeOK
    <3>4. QED BY <3>3, OswTP!SMTT("r30") DEF OswInTS
  <2>3. QED BY <2>1, <2>2, OswTP!SMTT("r30") DEF OswInTS
<1>9. OswAgreeInv'
  BY <1>0, <1>8, OswTP!SMTT("r30") DEF OswAgreeInv
<1>10. OswChunkInv'
  <2>1. \A s : OswChunkOK(s)' <=> OswChunkOK(s)
    BY <1>2, <1>4, OswTP!SMTT("r30") DEF OswChunkOK
  <2>2. QED BY <1>0, <1>8, <2>1, OswTP!SMTT("r30") DEF OswChunkInv
<1>11. QED BY <1>5, <1>6, <1>7, <1>9, <1>10, OswTP!SMTT("r30") DEF OswInv

(***************************************************************************)
(* AdvanceGcWatermark                                                       *)
(***************************************************************************)
LEMMA OswStepAdvance ==
  ASSUME OswInv, NEW g0 \in GarbageCollectors, AdvanceGcWatermark(g0)
  PROVE  OswInv'
<1> USE OswLabels, OswValuesFacts
<1>0. /\ TypeOK
      /\ OswStoreInv
      /\ \A w \in Writers : OswWInv(w)
      /\ OswAgreeInv
      /\ OswChunkInv
  BY OswTP!SMTT("r30") DEF OswInv
<1>2. /\ manifest' = [manifest EXCEPT !.gcWatermark = manifest.snapshotLsn,
                                      !.version = manifest.version + 1]
      /\ gcState' = [gcState EXCEPT ![g0] = DELETE]
      /\ gcWm' = [gcWm EXCEPT ![g0] = manifest.snapshotLsn]
      /\ chunk' = chunk /\ snapshot' = snapshot
      /\ wState' = wState /\ wManifestVersion' = wManifestVersion
      /\ wSafeLsn' = wSafeLsn /\ wNextLsn' = wNextLsn
      /\ wMachineData' = wMachineData /\ wSnapshottedLsns' = wSnapshottedLsns
      /\ wPendingApply' = wPendingApply
      /\ auxUsedValues' = auxUsedValues /\ auxObsSnapshots' = auxObsSnapshots
  BY OswTP!SMTT("r30") DEF AdvanceGcWatermark, writerVars, auxVars
<1>3. /\ manifest' \in [snapshotLsn : Nat, gcWatermark : Nat, version : Nat]
      /\ manifest'.snapshotLsn = manifest.snapshotLsn
      /\ manifest'.gcWatermark = manifest.snapshotLsn
      /\ manifest'.version = manifest.version + 1
  BY <1>0, <1>2, OswTP!SMTT("r30") DEF TypeOK
<1>4. TypeOK'
  BY <1>0, <1>2, <1>3, OswTP!SMTT("r30") DEF TypeOK
<1>5. OswStoreInv'
  BY <1>0, <1>2, <1>3, OswTP!SMTT("r30") DEF OswStoreInv, TypeOK
<1>6. \A w \in Writers : OswWInv(w)'
  <2> SUFFICES ASSUME NEW w \in Writers PROVE OswWInv(w)'
    BY OswTP!SMTT("r30")
  <2>1. OswWInv(w)
    BY <1>0, OswTP!SMTT("r30")
  <2>2. QED BY <2>1, <1>0, <1>2, <1>3, OswTP!SMTT("r30") DEF OswWInv, TypeOK
<1>7. \A s : OswInTS(s)' => OswInTS(s)
  <2> SUFFICES ASSUME NEW s, OswInTS(s)' PROVE OswInTS(s)
    BY OswTP!SMTT("r30")
  <2>1. CASE \E l \in WritableLsns : s \in auxObsSnapshots'[l]
    BY <1>2, <2>1, OswTP!SMTT("r30") DEF OswInTS
  <2>2. CASE \E w \in Writers : OswPend(w)' /\ s = wMachineData'[w] \o wPendingApply'[w]
    <3> SUFFICES ASSUME NEW w \in Writers, OswPend(w)',
                        s = wMachineData'[w] \o wPendingApply'[w]
                 PROVE  OswInTS(s)
      BY <2>2, OswTP!SMTT("r30")
    <3>1. OswWInv(w)
      BY <1>0, OswTP!SMTT("r30")
    <3>2. OswPend(w) /\ s = wMachineData[w] \o wPendingApply[w]
      BY <3>1, <1>0, <1>2, <1>3, OswTP!SMTT("r30") DEF OswPend, OswValid, OswWInv, TypeOK, OswStoreInv
    <3>3. QED BY <3>2, OswTP!SMTT("r30") DEF OswInTS
  <2>3. QED BY <2>1, <2>2, OswTP!SMTT("r30") DEF OswInTS
<1>8. \A s : OswChunkOK(s) => OswChunkOK(s)'
  BY <1>0, <1>2, <1>3, OswTP!SMTT("r30") DEF OswChunkOK, OswStoreInv, TypeOK
<1>9. OswAgreeInv'
  BY <1>0, <1>7, OswTP!SMTT("r30") DEF OswAgreeInv
<1>10. OswChunkInv'
  BY <1>0, <1>7, <1>8, OswTP!SMTT("r30") DEF OswChunkInv
<1>11. QED BY <1>4, <1>5, <1>6, <1>9, <1>10, OswTP!SMTT("r30") DEF OswInv

(***************************************************************************)
(* DeleteChunk                                                              *)
(***************************************************************************)
LEMMA OswStepDelChunk ==
  ASSUME OswInv, NEW g0 \in GarbageCollectors, DeleteChunk(g0)
  PROVE  OswInv'
<1> USE OswLabels, OswValuesFacts
<1>0. /\ TypeOK
      /\ OswStoreInv
      /\ \A w \in Writers : OswWInv(w)
      /\ OswAgreeInv
      /\ OswChunkInv
  BY OswTP!SMTT("r30") DEF OswInv
<1>1. PICK oswDc \in DOMAIN chunk :
        /\ oswDc <= gcWm[g0]
        /\ chunk' = [l \in (DOMAIN chunk \ {oswDc}) |-> chunk[l]]
        /\ UNCHANGED <<manifest, snapshot, writerVars, gcVars, auxVars>>
  BY OswTP!SMTT("r30") DEF DeleteChunk
<1>2. /\ manifest' = manifest /\ snapshot' = snapshot
      /\ wState' = wState /\ wManifestVersion' = wManifestVersion
      /\ wSafeLsn' = wSafeLsn /\ wNextLsn' = wNextLsn
      /\ wMachineData' = wMachineData /\ wSnapshottedLsns' = wSnapshottedLsns
      /\ wPendingApply' = wPendingApply
      /\ gcState' = gcState /\ gcWm' = gcWm
      /\ auxUsedValues' = auxUsedValues /\ auxObsSnapshots' = auxObsSnapshots
  BY <1>1, OswTP!SMTT("r30") DEF writerVars, gcVars, auxVars
<1>3. /\ DOMAIN chunk' = DOMAIN chunk \ {oswDc}
      /\ \A x \in DOMAIN chunk' : chunk'[x] = chunk[x]
      /\ oswDc <= manifest.gcWatermark
      /\ oswDc \in Nat
  BY <1>0, <1>1, OswTP!SMTT("r30") DEF OswStoreInv, TypeOK
<1>4. TypeOK'
  BY <1>0, <1>2, <1>3, OswTP!SMTT("r30") DEF TypeOK
<1>5. OswStoreInv'
  BY <1>0, <1>2, <1>3, OswTP!SMTT("r30") DEF OswStoreInv
<1>6. \A w \in Writers : OswWInv(w)'
  BY <1>0, <1>2, OswTP!SMTT("r30") DEF OswWInv
<1>7. \A s : OswInTS(s)' <=> OswInTS(s)
  BY <1>2, OswTP!SMTT("r30") DEF OswInTS, OswPend, OswValid
<1>8. \A s : OswChunkOK(s) => OswChunkOK(s)'
  BY <1>0, <1>2, <1>3, OswTP!SMTT("r30") DEF OswChunkOK, TypeOK
<1>9. OswAgreeInv'
  BY <1>0, <1>7, OswTP!SMTT("r30") DEF OswAgreeInv
<1>10. OswChunkInv'
  BY <1>0, <1>7, <1>8, OswTP!SMTT("r30") DEF OswChunkInv
<1>11. QED BY <1>4, <1>5, <1>6, <1>9, <1>10, OswTP!SMTT("r30") DEF OswInv

(***************************************************************************)
(* DeleteSnapshot                                                           *)
(***************************************************************************)
LEMMA OswStepDelSnap ==
  ASSUME OswInv, NEW g0 \in GarbageCollectors, DeleteSnapshot(g0)
  PROVE  OswInv'
<1> USE OswLabels, OswValuesFacts
<1>0. /\ TypeOK
      /\ OswStoreInv
      /\ \A w \in Writers : OswWInv(w)
      /\ OswAgreeInv
      /\ OswChunkInv
  BY OswTP!SMTT("r30") DEF OswInv
<1>1. PICK oswDs \in DOMAIN snapshot :
        /\ oswDs < gcWm[g0]
        /\ snapshot' = [l \in (DOMAIN snapshot \ {oswDs}) |-> snapshot[l]]
        /\ UNCHANGED <<chunk, manifest, writerVars, gcVars, auxVars>>
  BY OswTP!SMTT("r30") DEF DeleteSnapshot
<1>2. /\ manifest' = manifest /\ chunk' = chunk
      /\ wState' = wState /\ wManifestVersion' = wManifestVersion
      /\ wSafeLsn' = wSafeLsn /\ wNextLsn' = wNextLsn
      /\ wMachineData' = wMachineData /\ wSnapshottedLsns' = wSnapshottedLsns
      /\ wPendingApply' = wPendingApply
      /\ gcState' = gcState /\ gcWm' = gcWm
      /\ auxUsedValues' = auxUsedValues /\ auxObsSnapshots' = auxObsSnapshots
  BY <1>1, OswTP!SMTT("r30") DEF writerVars, gcVars, auxVars
<1>3. /\ DOMAIN snapshot' = DOMAIN snapshot \ {oswDs}
      /\ \A x \in DOMAIN snapshot' : snapshot'[x] = snapshot[x]
      /\ oswDs < manifest.snapshotLsn
      /\ oswDs \in Nat
  BY <1>0, <1>1, OswTP!SMTT("r30") DEF OswStoreInv, TypeOK
<1>4. TypeOK'
  BY <1>0, <1>2, <1>3, OswTP!SMTT("r30") DEF TypeOK
<1>5. OswStoreInv'
  BY <1>0, <1>2, <1>3, OswTP!SMTT("r30") DEF OswStoreInv, TypeOK
<1>6. \A w \in Writers : OswWInv(w)'
  <2> SUFFICES ASSUME NEW w \in Writers PROVE OswWInv(w)'
    BY OswTP!SMTT("r30")
  <2>1. OswWInv(w)
    BY <1>0, OswTP!SMTT("r30")
  <2>2. QED BY <2>1, <1>0, <1>2, <1>3, OswTP!SMTT("r30") DEF OswWInv, TypeOK
<1>7. \A s : OswInTS(s)' <=> OswInTS(s)
  BY <1>2, OswTP!SMTT("r30") DEF OswInTS, OswPend, OswValid
<1>8. \A s : OswChunkOK(s)' <=> OswChunkOK(s)
  BY <1>2, OswTP!SMTT("r30") DEF OswChunkOK
<1>9. OswAgreeInv'
  BY <1>0, <1>7, OswTP!SMTT("r30") DEF OswAgreeInv
<1>10. OswChunkInv'
  BY <1>0, <1>7, <1>8, OswTP!SMTT("r30") DEF OswChunkInv
<1>11. QED BY <1>4, <1>5, <1>6, <1>9, <1>10, OswTP!SMTT("r30") DEF OswInv

(***************************************************************************)
(* The invariant holds in every reachable state.                            *)
(***************************************************************************)
THEOREM OswInvariant == Spec => []OswInv
<1>1. Init => OswInv
  BY OswInitInv, OswTP!SMTT("r30")
<1>2. OswInv /\ [Next]_vars => OswInv'
  <2> SUFFICES ASSUME OswInv, [Next]_vars PROVE OswInv'
    BY OswTP!SMTT("r30")
  <2>1. CASE UNCHANGED vars
    BY <2>1, OswStepStutter, OswTP!SMTT("r30")
  <2>2. ASSUME NEW w \in Writers, SnapshotRecovery(w) PROVE OswInv'
    BY <2>2, OswStepSnapRec, OswTP!SMTT("r30")
  <2>3. ASSUME NEW w \in Writers, CatchupRecovery(w) PROVE OswInv'
    BY <2>3, OswStepCatchup, OswTP!SMTT("r30")
  <2>4. ASSUME NEW w \in Writers, Validate(w) PROVE OswInv'
    BY <2>4, OswStepValidate, OswTP!SMTT("r30")
  <2>5. ASSUME NEW w \in Writers, NEW v \in Values, AppendChunk(w, v) PROVE OswInv'
    BY <2>5, OswStepAppend, OswTP!SMTT("r30")
  <2>6. ASSUME NEW w \in Writers, WriteSnapshot(w) PROVE OswInv'
    BY <2>6, OswStepWriteSnap, OswTP!SMTT("r30")
  <2>7. ASSUME NEW w \in Writers, UpdateManifest(w) PROVE OswInv'
    BY <2>7, OswStepUpdate, OswTP!SMTT("r30")
  <2>8. ASSUME NEW g \in GarbageCollectors, AdvanceGcWatermark(g) PROVE OswInv'
    BY <2>8, OswStepAdvance, OswTP!SMTT("r30")
  <2>9. ASSUME NEW g \in GarbageCollectors, DeleteChunk(g) PROVE OswInv'
    BY <2>9, OswStepDelChunk, OswTP!SMTT("r30")
  <2>10. ASSUME NEW g \in GarbageCollectors, DeleteSnapshot(g) PROVE OswInv'
    BY <2>10, OswStepDelSnap, OswTP!SMTT("r30")
  <2>11. QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, OswTP!SMTT("r30") DEF Next
<1>3. QED BY <1>1, <1>2, OswTP!PTL DEF Spec
\* END AGENT HELPERS

THEOREM TypeOKInvariant == Spec => []TypeOK
\* BEGIN AGENT PROOF OSWALD/OswaldProof_TypeOKInvariant.tla
<1>1. OswInv => TypeOK
  BY OswTP!SMTT("r30") DEF OswInv
<1>2. QED BY OswInvariant, <1>1, OswTP!PTL
\* END AGENT PROOF OSWALD/OswaldProof_TypeOKInvariant.tla

THEOREM ConsistentWriterSnapshotsInvariant == Spec => []ConsistentWriterSnapshots
\* BEGIN AGENT PROOF OSWALD/OswaldProof_ConsistentWriterSnapshotsInvariant.tla
<1>1. OswInv => ConsistentWriterSnapshots
  <2> SUFFICES ASSUME OswInv PROVE ConsistentWriterSnapshots
    BY OswTP!SMTT("r30")
  <2>0. /\ TypeOK
        /\ OswStoreInv
        /\ \A w \in Writers : OswWInv(w)
        /\ OswAgreeInv
    BY OswTP!SMTT("r30") DEF OswInv
  <2>1. ASSUME NEW w \in Writers, wState[w] = READY
        PROVE  /\ Len(wMachineData[w]) = WriterLsn(w)
               /\ wMachineData[w] \in auxObsSnapshots[WriterLsn(w)]
    BY <2>0, <2>1, OswTP!SMTT("r30") DEF OswWInv, WriterLsn
  <2>2. ASSUME NEW w1 \in Writers, NEW w2 \in Writers,
               wState[w1] = READY, wState[w2] = READY,
               WriterLsn(w1) <= WriterLsn(w2)
        PROVE  SeqPrefixOf(wMachineData[w1], wMachineData[w2])
    <3>1. /\ wMachineData[w1] \in Seq(Values)
          /\ wMachineData[w2] \in Seq(Values)
          /\ Len(wMachineData[w1]) = wNextLsn[w1] - 1
          /\ Len(wMachineData[w2]) = wNextLsn[w2] - 1
          /\ wMachineData[w1] \in auxObsSnapshots[wNextLsn[w1] - 1]
          /\ wMachineData[w2] \in auxObsSnapshots[wNextLsn[w2] - 1]
          /\ wNextLsn[w1] - 1 \in WritableLsns
          /\ wNextLsn[w2] - 1 \in WritableLsns
      BY <2>0, <2>2, OswUsedFacts, OswValuesFacts, OswTP!SMTT("r30") DEF OswWInv, TypeOK
    <3>2. OswInTS(wMachineData[w1]) /\ OswInTS(wMachineData[w2])
      BY <3>1, OswTP!SMTT("r30") DEF OswInTS
    <3>3. OswAgree(wMachineData[w1], wMachineData[w2])
      BY <3>2, <2>0, OswTP!SMTT("r30") DEF OswAgreeInv
    <3>4. QED BY <3>1, <3>3, <2>2, OswTP!SMTT("r30") DEF SeqPrefixOf, OswAgree, WriterLsn
  <2>3. QED BY <2>1, <2>2, OswTP!SMTT("r30") DEF ConsistentWriterSnapshots
<1>2. QED BY OswInvariant, <1>1, OswTP!PTL
\* END AGENT PROOF OSWALD/OswaldProof_ConsistentWriterSnapshotsInvariant.tla

THEOREM ConsistentObservedSnapshotsInvariant == Spec => []ConsistentObservedSnapshots
\* BEGIN AGENT PROOF OSWALD/OswaldProof_ConsistentObservedSnapshotsInvariant.tla
<1>1. OswInv => ConsistentObservedSnapshots
  <2> SUFFICES ASSUME OswInv PROVE ConsistentObservedSnapshots
    BY OswTP!SMTT("r30")
  <2>0. /\ TypeOK
        /\ OswStoreInv
        /\ OswAgreeInv
    BY OswTP!SMTT("r30") DEF OswInv
  <2>1. ASSUME NEW l \in WritableLsns, NEW x \in auxObsSnapshots[l],
               NEW y \in auxObsSnapshots[l]
        PROVE  x = y
    <3>1. /\ x \in Seq(Values) /\ y \in Seq(Values)
          /\ Len(x) = l /\ Len(y) = l
      BY <2>0, OswTP!SMTT("r30") DEF TypeOK, OswStoreInv
    <3>2. OswInTS(x) /\ OswInTS(y)
      BY OswTP!SMTT("r30") DEF OswInTS
    <3>3. OswAgree(x, y)
      BY <3>2, <2>0, OswTP!SMTT("r30") DEF OswAgreeInv
    <3>4. \A i \in 1 .. Len(x) : x[i] = y[i]
      BY <3>1, <3>3, OswTP!SMTT("r30") DEF OswAgree
    <3>5. QED BY <3>1, <3>4, OswSeqExt, OswTP!SMTT("r30")
  <2>2. ASSUME NEW l \in WritableLsns
        PROVE  Cardinality(auxObsSnapshots[l]) <= 1
    <3>1. CASE auxObsSnapshots[l] = {}
      BY <3>1, OswFinEmpty, OswTP!SMTT("r30")
    <3>2. CASE auxObsSnapshots[l] # {}
      <4>1. PICK x \in auxObsSnapshots[l] : TRUE
        BY <3>2, OswTP!SMTT("r30")
      <4>2. auxObsSnapshots[l] = {x}
        BY <2>1, <4>1, OswTP!SMTT("r30")
      <4>3. QED BY <4>2, OswFinSingleton, OswTP!SMTT("r30")
    <3>3. QED BY <3>1, <3>2, OswTP!SMTT("r30")
  <2>3. ASSUME NEW e \in WritableLsns, NEW lt \in WritableLsns, e <= lt,
               NEW es \in auxObsSnapshots[e], NEW ls \in auxObsSnapshots[lt]
        PROVE  SeqPrefixOf(es, ls)
    <3>1. /\ es \in Seq(Values) /\ ls \in Seq(Values)
          /\ Len(es) = e /\ Len(ls) = lt
      BY <2>0, OswTP!SMTT("r30") DEF TypeOK, OswStoreInv
    <3>2. OswInTS(es) /\ OswInTS(ls)
      BY OswTP!SMTT("r30") DEF OswInTS
    <3>3. OswAgree(es, ls)
      BY <3>2, <2>0, OswTP!SMTT("r30") DEF OswAgreeInv
    <3>4. QED BY <2>3, <3>1, <3>3, OswTP!SMTT("r30") DEF SeqPrefixOf, OswAgree
  <2>4. QED BY <2>0, <2>2, <2>3, OswTP!SMTT("r30") DEF ConsistentObservedSnapshots, OswStoreInv
<1>2. QED BY OswInvariant, <1>1, OswTP!PTL
\* END AGENT PROOF OSWALD/OswaldProof_ConsistentObservedSnapshotsInvariant.tla
====
