---- MODULE SlateDBWALProof ----
EXTENDS SlateDBWALProofDefs

IvResetLoad == [loaded |-> FALSE, checked |-> FALSE, valid |-> FALSE]
IvActive == {WRITE_FENCE, VALIDATE_BEFORE_RETRY, VALIDATE_BEFORE_REPLAY, LOAD_SNAPSHOT,
             REPLAY_WAL, VALIDATE_AFTER_REPLAY, VALIDATE_BEFORE_NOT_FOUND, READY, COMMIT_SNAPSHOT}
IvValidate == {VALIDATE_BEFORE_RETRY, VALIDATE_BEFORE_REPLAY, VALIDATE_AFTER_REPLAY,
               VALIDATE_BEFORE_NOT_FOUND}
IvPost == {VALIDATE_BEFORE_REPLAY, LOAD_SNAPSHOT, REPLAY_WAL, VALIDATE_AFTER_REPLAY,
           VALIDATE_BEFORE_NOT_FOUND, READY, COMMIT_SNAPSHOT}
IvPreSt == {CHECK_BOUNDARY, WRITE_FENCE, VALIDATE_BEFORE_RETRY, VALIDATE_BEFORE_REPLAY}

IvHPh(md, j, h) ==
    /\ Len(md) <= Len(h)
    /\ \A i \in 1..Len(md) : md[i] = h[i].value /\ h[i].walId < j
    /\ \A i \in (Len(md)+1)..Len(h) : h[i].walId >= j

IvOwnS(st, man, ep, lm) ==
    \/ st = CHECK_BOUNDARY /\ man = lm
    \/ st \in IvActive /\ ep = lm.writerEpoch

IvWillPassS(man, ep, ld, lm) ==
    /\ man.writerEpoch = ep
    /\ (ld.checked => ld.valid)
    /\ (~ld.loaded => man = lm)

IvNextS(st, n) == IF st \in {VALIDATE_BEFORE_RETRY, VALIDATE_BEFORE_REPLAY} THEN n + 1 ELSE n

IvLivePreS(st, man, ep, ld, lm, bmid) ==
    \/ st = CHECK_BOUNDARY /\ man.id > bmid
    \/ st = WRITE_FENCE
    \/ st = VALIDATE_BEFORE_RETRY /\ IvWillPassS(man, ep, ld, lm)

IvLivePostS(st, man, ep, ld, lm) ==
    \/ st \in {VALIDATE_BEFORE_REPLAY, LOAD_SNAPSHOT, REPLAY_WAL} /\ IvOwnS(st, man, ep, lm)
    \/ st = VALIDATE_AFTER_REPLAY /\ IvWillPassS(man, ep, ld, lm)
    \/ st \in {READY, COMMIT_SNAPSHOT}

IvOwn(w) == IvOwnS(wState[w], wManifest[w], wEpoch[w], ReadLastManifest)
IvWillPass(w) == IvWillPassS(wManifest[w], wEpoch[w], wManifestLoad[w], ReadLastManifest)
IvNext(w) == IvNextS(wState[w], wNextWalId[w])
IvLivePre(w) == IvLivePreS(wState[w], wManifest[w], wEpoch[w], wManifestLoad[w],
                           ReadLastManifest, boundary.manifestId)
IvLivePost(w) == IvLivePostS(wState[w], wManifest[w], wEpoch[w], wManifestLoad[w],
                             ReadLastManifest)

IvM_Dom == /\ LastManifestId \in DOMAIN manifest
           /\ \A k \in DOMAIN manifest : k <= LastManifestId
IvM_Key == \A k \in DOMAIN manifest :
              \/ k = 0 /\ manifest[k].id = 1
              \/ k >= 2 /\ manifest[k].id = k
IvM_Hole == \A k \in 2..LastManifestId : k \notin DOMAIN manifest => k <= boundary.manifestId
IvM_Bnd == boundary.manifestId < ReadLastManifest.id
IvM_Rep == ReadLastManifest.replayAfterWalId >= 1
IvManInv == IvM_Dom /\ IvM_Key /\ IvM_Hole /\ IvM_Bnd /\ IvM_Rep

IvL_Max == DOMAIN wal # {} => (LastWalId \in DOMAIN wal /\ \A i \in DOMAIN wal : i <= LastWalId)
IvL_Rep == ReadLastManifest.replayAfterWalId <= LastWalId + 1
IvL_NH == \A i \in ReadLastManifest.replayAfterWalId..LastWalId : i \in DOMAIN wal
IvL_HRange == \A i \in 1..Len(auxWrittenEntries) :
                 1 <= auxWrittenEntries[i].walId /\ auxWrittenEntries[i].walId <= LastWalId
IvL_HInc == \A i, k \in 1..Len(auxWrittenEntries) :
                 i < k => auxWrittenEntries[i].walId < auxWrittenEntries[k].walId
IvL_DH == \A j \in DOMAIN wal : wal[j].kind = DATA =>
             \E i \in 1..Len(auxWrittenEntries) :
                auxWrittenEntries[i].walId = j /\ auxWrittenEntries[i].value = wal[j].value
IvL_WH == \A i \in 1..Len(auxWrittenEntries) :
             auxWrittenEntries[i].walId >= ReadLastManifest.replayAfterWalId =>
                /\ auxWrittenEntries[i].walId \in DOMAIN wal
                /\ wal[auxWrittenEntries[i].walId].kind = DATA
                /\ wal[auxWrittenEntries[i].walId].value = auxWrittenEntries[i].value
IvL_Snap == \/ ReadLastManifest.replayAfterWalId = 1
            \/ /\ ReadLastManifest.replayAfterWalId - 1 \in DOMAIN snapshot
               /\ IvHPh(snapshot[ReadLastManifest.replayAfterWalId - 1],
                        ReadLastManifest.replayAfterWalId, auxWrittenEntries)
IvWalInv == IvL_Max /\ IvL_Rep /\ IvL_NH /\ IvL_HRange /\ IvL_HInc /\ IvL_DH /\ IvL_WH /\ IvL_Snap

\* ---- per-GC invariant, parametrized by the GC-local state and the relevant globals
IvG_ManS(gst, gman, lm) ==
    /\ gman = NIL => gst = IDLE
    /\ gman # NIL => /\ gman.id <= lm.id
                     /\ gman.replayAfterWalId <= lm.replayAfterWalId
                     /\ gman.id >= 1
IvG_BndS(gst, gbd, bnd) ==
    /\ gbd = NIL => gst \in {IDLE, LOAD_BOUNDARY}
    /\ gbd # NIL => gbd.version <= bnd.version
IvG_AdvS(gst, gbd, gman) == gst = ADVANCE_BOUNDARY => gbd.manifestId < gman.id
IvG_DelS(gst, gty, gbd, bnd) == (gst = DELETE /\ gty = MANIFEST_GC) =>
                                   /\ 1 <= gbd.manifestId
                                   /\ gbd.manifestId <= bnd.manifestId
IvG_LwS(glw, lw) == glw <= lw
IvG_TyS(gst, gty) == gst = FIND_LAST_WAL_ID => gty # MANIFEST_GC
IvGcInvS(gst, gty, glw, gbd, gman, lm, bnd, lw) ==
    /\ IvG_TyS(gst, gty)
    /\ IvG_ManS(gst, gman, lm)
    /\ IvG_BndS(gst, gbd, bnd)
    /\ IvG_AdvS(gst, gbd, gman)
    /\ IvG_DelS(gst, gty, gbd, bnd)
    /\ IvG_LwS(glw, lw)
IvGcInv(gc) == IvGcInvS(gcState[gc], gcType[gc], gcLastWalId[gc], gcBoundary[gc], gcManifest[gc],
                        ReadLastManifest, boundary, LastWalId)

\* ---- per-writer invariant, parametrized by the writer-local state and the relevant globals
IvW_NilS(st, man, ld) == man = NIL => (st = IDLE /\ ld.loaded = FALSE)
IvW_ManS(man, lm, lw) ==
    man # NIL =>
       /\ man.id <= lm.id
       /\ man.id >= 1
       /\ (man.id = lm.id => man = lm)
       /\ man.replayAfterWalId >= 1
       /\ man.replayAfterWalId <= lw + 1
IvW_ChkS(ld) == ld.checked => ld.loaded
IvW_ResetS(st, ld) == st \notin IvValidate \cup {IDLE} => ld = IvResetLoad
IvW_NPosS(nx) == nx >= 1
IvW_EpS(st, ep, man, lm) == st \in IvActive => (ep <= lm.writerEpoch /\ ep <= man.writerEpoch)
IvW_EpEqS(st, ep, man) == st \in IvActive \ IvValidate => man.writerEpoch = ep
IvW_EpValS(st, ep, man, ld) == (st \in IvValidate /\ ld.loaded = FALSE) => man.writerEpoch = ep
IvW_CBS(st, man, lm, bmid) == (st = CHECK_BOUNDARY /\ man.id > bmid) =>
                                 (man = lm \/ man.writerEpoch < lm.writerEpoch)
IvW_FenS(st, ep, lm) == st = FENCED => ep < lm.writerEpoch
IvW_NxAS(st, nx, lw) == st \in {CLAIM_EPOCH, CHECK_BOUNDARY, WRITE_FENCE} => nx <= lw + 1
IvW_NxBS(st, nx, lw) == st = VALIDATE_BEFORE_RETRY => nx <= lw
IvW_ClaimS(st, man, nx) == st = CLAIM_EPOCH => man.replayAfterWalId <= nx
IvW_FrontS(st, man, ep, ld, nx, lm, lw, wl) ==
    IvLivePostS(st, man, ep, ld, lm) =>
       \/ IvNextS(st, nx) = lw + 1
       \/ IvNextS(st, nx) \in DOMAIN wl /\ wl[IvNextS(st, nx)].kind = FENCE
IvW_HistS(st, man, ep, ld, nx, md, lm, hist) ==
    (\/ st \in {READY, COMMIT_SNAPSHOT}
     \/ st = VALIDATE_AFTER_REPLAY /\ IvWillPassS(man, ep, ld, lm)) =>
       IvHPh(md, nx, hist)
IvW_NFS(st, man, ep, ld, lm) == st = VALIDATE_BEFORE_NOT_FOUND => ~IvWillPassS(man, ep, ld, lm)
IvO_ManS(st, man, ep, lm) == IvOwnS(st, man, ep, lm) => man = lm
IvO_RepS(st, man, ep, nx, lm) ==
    IvOwnS(st, man, ep, lm) => (st \in IvPreSt => lm.replayAfterWalId <= nx)
IvO_FrontS(st, man, ep, nx, lm, lw) ==
    IvOwnS(st, man, ep, lm) => (st \in IvPost => IvNextS(st, nx) = lw + 1)
IvO_ValidS(st, man, ep, ld, lm) ==
    IvOwnS(st, man, ep, lm) => (st \in IvValidate => (ld.checked => ld.valid))
IvO_NFS(st, man, ep, lm) == IvOwnS(st, man, ep, lm) => st # VALIDATE_BEFORE_NOT_FOUND
IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist) ==
    IvOwnS(st, man, ep, lm) => (st = REPLAY_WAL =>
        /\ lm.replayAfterWalId <= rid
        /\ rid <= nx
        /\ IvHPh(md, rid, hist))
IvO_CommitS(st, man, ep, nx, md, lm, sn) ==
    IvOwnS(st, man, ep, lm) => (st = COMMIT_SNAPSHOT =>
        /\ nx - 1 \in DOMAIN sn
        /\ sn[nx - 1] = md)

IvW_NotNFS(st) == st # NOT_FOUND

IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl, sn, hist) ==
  /\ IvW_NilS(st, man, ld)
  /\ IvW_ManS(man, lm, lw)
  /\ IvW_ChkS(ld)
  /\ IvW_ResetS(st, ld)
  /\ IvW_NPosS(nx)
  /\ IvW_EpS(st, ep, man, lm)
  /\ IvW_EpEqS(st, ep, man)
  /\ IvW_EpValS(st, ep, man, ld)
  /\ IvW_CBS(st, man, lm, bmid)
  /\ IvW_FenS(st, ep, lm)
  /\ IvW_NxAS(st, nx, lw)
  /\ IvW_NxBS(st, nx, lw)
  /\ IvW_ClaimS(st, man, nx)
  /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wl)
  /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist)
  /\ IvW_NFS(st, man, ep, ld, lm)
  /\ IvO_ManS(st, man, ep, lm)
  /\ IvO_RepS(st, man, ep, nx, lm)
  /\ IvO_FrontS(st, man, ep, nx, lm, lw)
  /\ IvO_ValidS(st, man, ep, ld, lm)
  /\ IvO_NFS(st, man, ep, lm)
  /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
  /\ IvO_CommitS(st, man, ep, nx, md, lm, sn)
  /\ IvW_NotNFS(st)

IvWInv(w) == IvWInvS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                     wMachineData[w], wReplayId[w], ReadLastManifest, LastWalId,
                     boundary.manifestId, wal, snapshot, auxWrittenEntries)

IvP_Uniq == \A w1, w2 \in Writers : IvOwn(w1) /\ IvOwn(w2) => w1 = w2
IvP_Pre == \A u, o \in Writers :
              (IvLivePre(u) /\ ~IvOwn(u) /\ IvOwn(o) /\ wState[o] \in IvPost) =>
                 IvNext(u) <= LastWalId
IvP_Post == \A w1, w2 \in Writers :
              (/\ IvLivePost(w1) /\ IvLivePost(w2)
               /\ IvNext(w1) = LastWalId + 1 /\ IvNext(w2) = LastWalId + 1) => w1 = w2
IvP_Ex == ReadLastManifest.writerEpoch >= 1 => \E w \in Writers : IvOwn(w)
IvPairInv == IvP_Uniq /\ IvP_Pre /\ IvP_Post /\ IvP_Ex

IvInv ==
  /\ TypeOK
  /\ IvManInv
  /\ IvWalInv
  /\ \A gc \in GarbageCollectors : IvGcInv(gc)
  /\ \A w \in Writers : IvWInv(w)
  /\ IvPairInv

GivenInvariant == IvInv

\* BEGIN AGENT HELPERS
LOCAL IvTP == INSTANCE TLAPS
LOCAL IvNI == INSTANCE NaturalsInduction
LOCAL IvFS == INSTANCE FiniteSetTheorems

LEMMA IvMaxIs == \A S, m : (S \subseteq Int /\ m \in S /\ \A y \in S : y <= m) => Max(S) = m
  BY IvTP!SMTT("r10") DEF Max

IvMaxExP(N) == \A S \in SUBSET Nat : (S # {} /\ \A y \in S : y <= N) => \E m \in S : \A y \in S : y <= m

LEMMA IvMaxEx == \A N \in Nat : IvMaxExP(N)
<1>1. IvMaxExP(0)
  BY IvTP!SMTT("r10") DEF IvMaxExP
<1>2. \A n \in Nat : IvMaxExP(n) => IvMaxExP(n+1)
  <2> SUFFICES ASSUME NEW n \in Nat, IvMaxExP(n), NEW S \in SUBSET Nat, S # {}, \A y \in S : y <= n+1
               PROVE \E m \in S : \A y \in S : y <= m
    BY IvTP!SMTT("r10") DEF IvMaxExP
  <2>1. CASE n+1 \in S
    BY <2>1, IvTP!SMTT("r10")
  <2>2. CASE n+1 \notin S
    BY <2>2, IvTP!SMTT("r10") DEF IvMaxExP
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, IvNI!NatInduction, IvTP!Isa

LEMMA IvBrFin == \A S : IvFS!IsFiniteSet(S) <=> IsFiniteSet(S)
  BY IvTP!Zenon DEF IvFS!IsFiniteSet, IsFiniteSet

LEMMA IvBrCard == \A S : IvFS!Cardinality(S) = Cardinality(S)
  BY IvTP!Zenon DEF IvFS!Cardinality, Cardinality

LEMMA IvBrSurj == \A S, T : IvFS!Surjection(S, T) = Surjection(S, T)
  BY IvTP!Zenon DEF IvFS!Surjection, Surjection

LEMMA IvBrInj == \A S, T : IvFS!Injection(S, T) = Injection(S, T)
  BY IvTP!Zenon DEF IvFS!Injection, Injection, IvFS!IsInjective, IsInjective

IvLabels == <<IDLE, FIND_NEXT_WAL_ID, CLAIM_EPOCH, CHECK_BOUNDARY, WRITE_FENCE, VALIDATE_BEFORE_RETRY,
              VALIDATE_BEFORE_REPLAY, VALIDATE_BEFORE_NOT_FOUND, LOAD_SNAPSHOT, REPLAY_WAL,
              VALIDATE_AFTER_REPLAY, READY, COMMIT_SNAPSHOT, FENCED, NOT_FOUND, MANIFEST_GC, WAL_GC,
              LOAD_BOUNDARY, COMPUTE_BOUNDARY, ADVANCE_BOUNDARY, FIND_LAST_WAL_ID, DELETE, DONE, DATA,
              FENCE, ILLEGAL_STATE>>

IvLabelSet == {IDLE, FIND_NEXT_WAL_ID, CLAIM_EPOCH, CHECK_BOUNDARY, WRITE_FENCE, VALIDATE_BEFORE_RETRY,
               VALIDATE_BEFORE_REPLAY, VALIDATE_BEFORE_NOT_FOUND, LOAD_SNAPSHOT, REPLAY_WAL,
               VALIDATE_AFTER_REPLAY, READY, COMMIT_SNAPSHOT, FENCED, NOT_FOUND, MANIFEST_GC, WAL_GC,
               LOAD_BOUNDARY, COMPUTE_BOUNDARY, ADVANCE_BOUNDARY, FIND_LAST_WAL_ID, DELETE, DONE, DATA,
               FENCE, ILLEGAL_STATE}

LEMMA IvLabelsInj == \A i, j \in 1..26 : IvLabels[i] = IvLabels[j] => i = j
<1> DEFINE f == [i \in 1..26 |-> IvLabels[i]]
<1>1. IsFiniteSet(1..26) /\ Cardinality(1..26) = 26
  <2>1. IvFS!IsFiniteSet(1..26) /\ IvFS!Cardinality(1..26) = 26
    BY IvFS!FS_Interval, IvTP!SMTT("r10")
  <2> QED BY <2>1, IvBrFin, IvBrCard, IvTP!SMTT("r10")
<1>2. Cardinality(IvLabelSet) = 26
  BY DistinctLabels, IvTP!SMTT("r10") DEF IvLabelSet
<1>3. f \in Surjection(1..26, IvLabelSet)
  BY IvTP!SMTT("r30") DEF Surjection, IvLabels, IvLabelSet
<1>4. f \in IvFS!Injection(1..26, IvLabelSet)
  <2>1. IvFS!IsFiniteSet(1..26) /\ IvFS!Cardinality(1..26) = IvFS!Cardinality(IvLabelSet)
    BY <1>1, <1>2, IvBrFin, IvBrCard, IvTP!SMTT("r10")
  <2>2. f \in IvFS!Surjection(1..26, IvLabelSet)
    BY <1>3, IvBrSurj, IvTP!SMTT("r10")
  <2> QED BY <2>1, <2>2, IvFS!FS_SurjSameCardinalityImpliesInj, IvTP!Zenon
<1> QED BY <1>4, IvBrInj, IvTP!SMTT("r10") DEF Injection, IsInjective

IvCode(x) == CHOOSE i \in 1..26 : IvLabels[i] = x

IvCodes == /\ IvCode(IDLE) = 1
  /\ IvCode(FIND_NEXT_WAL_ID) = 2
  /\ IvCode(CLAIM_EPOCH) = 3
  /\ IvCode(CHECK_BOUNDARY) = 4
  /\ IvCode(WRITE_FENCE) = 5
  /\ IvCode(VALIDATE_BEFORE_RETRY) = 6
  /\ IvCode(VALIDATE_BEFORE_REPLAY) = 7
  /\ IvCode(VALIDATE_BEFORE_NOT_FOUND) = 8
  /\ IvCode(LOAD_SNAPSHOT) = 9
  /\ IvCode(REPLAY_WAL) = 10
  /\ IvCode(VALIDATE_AFTER_REPLAY) = 11
  /\ IvCode(READY) = 12
  /\ IvCode(COMMIT_SNAPSHOT) = 13
  /\ IvCode(FENCED) = 14
  /\ IvCode(NOT_FOUND) = 15
  /\ IvCode(MANIFEST_GC) = 16
  /\ IvCode(WAL_GC) = 17
  /\ IvCode(LOAD_BOUNDARY) = 18
  /\ IvCode(COMPUTE_BOUNDARY) = 19
  /\ IvCode(ADVANCE_BOUNDARY) = 20
  /\ IvCode(FIND_LAST_WAL_ID) = 21
  /\ IvCode(DELETE) = 22
  /\ IvCode(DONE) = 23
  /\ IvCode(DATA) = 24
  /\ IvCode(FENCE) = 25
  /\ IvCode(ILLEGAL_STATE) = 26

LEMMA IvCodesLem == IvCodes
<1>1. IvCode(IDLE) = 1
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>2. IvCode(FIND_NEXT_WAL_ID) = 2
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>3. IvCode(CLAIM_EPOCH) = 3
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>4. IvCode(CHECK_BOUNDARY) = 4
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>5. IvCode(WRITE_FENCE) = 5
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>6. IvCode(VALIDATE_BEFORE_RETRY) = 6
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>7. IvCode(VALIDATE_BEFORE_REPLAY) = 7
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>8. IvCode(VALIDATE_BEFORE_NOT_FOUND) = 8
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>9. IvCode(LOAD_SNAPSHOT) = 9
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>10. IvCode(REPLAY_WAL) = 10
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>11. IvCode(VALIDATE_AFTER_REPLAY) = 11
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>12. IvCode(READY) = 12
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>13. IvCode(COMMIT_SNAPSHOT) = 13
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>14. IvCode(FENCED) = 14
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>15. IvCode(NOT_FOUND) = 15
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>16. IvCode(MANIFEST_GC) = 16
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>17. IvCode(WAL_GC) = 17
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>18. IvCode(LOAD_BOUNDARY) = 18
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>19. IvCode(COMPUTE_BOUNDARY) = 19
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>20. IvCode(ADVANCE_BOUNDARY) = 20
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>21. IvCode(FIND_LAST_WAL_ID) = 21
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>22. IvCode(DELETE) = 22
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>23. IvCode(DONE) = 23
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>24. IvCode(DATA) = 24
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>25. IvCode(FENCE) = 25
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1>26. IvCode(ILLEGAL_STATE) = 26
  BY IvLabelsInj, IvTP!SMTT("r10") DEF IvCode, IvLabels
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, <1>19, <1>20, <1>21, <1>22, <1>23, <1>24, <1>25, <1>26, IvTP!SMTT("r10") DEF IvCodes

\* Commonly used, typed consequences of the invariant.
LEMMA IvFacts ==
  ASSUME IvInv
  PROVE /\ DOMAIN manifest \subseteq Nat
        /\ LastManifestId \in DOMAIN manifest
        /\ \A k \in DOMAIN manifest : k <= LastManifestId
        /\ LastManifestId \in Nat
        /\ ReadLastManifest \in ManifestType
        /\ \/ LastManifestId = 0 /\ ReadLastManifest.id = 1
           \/ LastManifestId >= 2 /\ ReadLastManifest.id = LastManifestId
        /\ DOMAIN wal \subseteq Nat
        /\ LastWalId \in Nat
        /\ \A i \in DOMAIN wal : i <= LastWalId
        /\ DOMAIN wal # {} => LastWalId \in DOMAIN wal
        /\ boundary \in BoundaryType
        /\ boundary.manifestId < ReadLastManifest.id
        /\ ReadLastManifest.replayAfterWalId >= 1
        /\ ReadLastManifest.replayAfterWalId <= LastWalId + 1
        /\ \A i \in ReadLastManifest.replayAfterWalId..LastWalId : i \in DOMAIN wal
        /\ \A u \in Writers : IvNext(u) \in Nat
<1>1. /\ DOMAIN manifest \subseteq Nat
      /\ LastManifestId \in DOMAIN manifest
      /\ \A k \in DOMAIN manifest : k <= LastManifestId
      /\ LastManifestId \in Nat
      /\ ReadLastManifest \in ManifestType
  BY IvTP!SMTT("r10") DEF IvInv, TypeOK, IvManInv, IvM_Dom, ReadLastManifest
<1>2. \/ LastManifestId = 0 /\ ReadLastManifest.id = 1
      \/ LastManifestId >= 2 /\ ReadLastManifest.id = LastManifestId
  BY <1>1, IvTP!SMTT("r10") DEF IvInv, IvManInv, IvM_Key, ReadLastManifest
<1>3. /\ DOMAIN wal \subseteq Nat
      /\ LastWalId \in Nat
      /\ \A i \in DOMAIN wal : i <= LastWalId
      /\ DOMAIN wal # {} => LastWalId \in DOMAIN wal
  BY IvTP!SMTT("r10") DEF IvInv, TypeOK, IvWalInv, IvL_Max, LastWalId
<1>4. /\ boundary \in BoundaryType
      /\ boundary.manifestId < ReadLastManifest.id
      /\ ReadLastManifest.replayAfterWalId >= 1
      /\ ReadLastManifest.replayAfterWalId <= LastWalId + 1
      /\ \A i \in ReadLastManifest.replayAfterWalId..LastWalId : i \in DOMAIN wal
  BY IvTP!SMTT("r10") DEF IvInv, TypeOK, IvManInv, IvM_Bnd, IvM_Rep, IvWalInv, IvL_Rep, IvL_NH
<1>5. \A u \in Writers : IvNext(u) \in Nat
  BY IvTP!SMTT("r10") DEF IvInv, TypeOK, IvNext, IvNextS
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, IvTP!SMTT("r10")

IvSame(u) == /\ wState'[u] = wState[u] /\ wEpoch'[u] = wEpoch[u] /\ wManifest'[u] = wManifest[u]
             /\ wManifestLoad'[u] = wManifestLoad[u] /\ wNextWalId'[u] = wNextWalId[u]
             /\ wMachineData'[u] = wMachineData[u] /\ wReplayId'[u] = wReplayId[u]

\* Pair invariant preservation when only writer w's local state changes and the
\* globals relevant to the pair invariant (last manifest, last WAL id, boundary) are fixed.
LEMMA IvPairFrame ==
  ASSUME IvPairInv, NEW w \in Writers,
         ReadLastManifest' = ReadLastManifest, LastWalId' = LastWalId, boundary' = boundary,
         LastWalId \in Nat, \A u \in Writers : IvNext(u) \in Nat, IvNext(w)' \in Nat,
         \A u \in Writers \ {w} : IvSame(u),
         IvOwn(w)' <=> IvOwn(w),
         IvLivePre(w)' /\ ~IvOwn(w)' => IvLivePre(w) /\ IvNext(w)' <= IvNext(w),
         IvOwn(w)' /\ wState'[w] \in IvPost => wState[w] \in IvPost,
         IvLivePost(w)' => IvLivePost(w) /\ IvNext(w)' = IvNext(w)
  PROVE IvPairInv'
<1>1. \A u \in Writers \ {w} : /\ (IvOwn(u)' <=> IvOwn(u)) /\ (IvLivePre(u)' <=> IvLivePre(u))
                               /\ (IvLivePost(u)' <=> IvLivePost(u)) /\ IvNext(u)' = IvNext(u)
                               /\ wState'[u] = wState[u]
  BY IvTP!SMTT("r10") DEF IvSame, IvOwn, IvLivePre, IvLivePost, IvNext
<1>2. \A u \in Writers : IvOwn(u)' <=> IvOwn(u)
  BY <1>1, IvTP!SMTT("r10")
<1>3. IvP_Uniq'
  BY <1>2, IvTP!SMTT("r10") DEF IvPairInv, IvP_Uniq
<1>4. IvP_Ex'
  BY <1>2, IvTP!SMTT("r10") DEF IvPairInv, IvP_Ex
<1>5. IvP_Pre'
  <2> SUFFICES ASSUME NEW u \in Writers, NEW o \in Writers,
                      IvLivePre(u)', ~IvOwn(u)', IvOwn(o)', wState'[o] \in IvPost
               PROVE IvNext(u)' <= LastWalId'
    BY IvTP!SMTT("r10") DEF IvP_Pre
  <2>1. CASE u = w /\ o = w
    BY <2>1, IvTP!SMTT("r10")
  <2>2. CASE u = w /\ o # w
    BY <2>2, <1>1, IvTP!SMTT("r10") DEF IvPairInv, IvP_Pre
  <2>3. CASE u # w /\ o = w
    BY <2>3, <1>1, IvTP!SMTT("r10") DEF IvPairInv, IvP_Pre
  <2>4. CASE u # w /\ o # w
    BY <2>4, <1>1, IvTP!SMTT("r10") DEF IvPairInv, IvP_Pre
  <2> QED BY <2>1, <2>2, <2>3, <2>4, IvTP!SMTT("r5")
<1>6. IvP_Post'
  <2> SUFFICES ASSUME NEW w1 \in Writers, NEW w2 \in Writers,
                      IvLivePost(w1)', IvLivePost(w2)',
                      IvNext(w1)' = LastWalId' + 1, IvNext(w2)' = LastWalId' + 1
               PROVE w1 = w2
    BY IvTP!SMTT("r10") DEF IvP_Post
  <2>1. CASE w1 = w \/ w2 = w
    BY <2>1, <1>1, IvTP!SMTT("r10") DEF IvPairInv, IvP_Post
  <2>2. CASE w1 # w /\ w2 # w
    BY <2>2, <1>1, IvTP!SMTT("r10") DEF IvPairInv, IvP_Post
  <2> QED BY <2>1, <2>2, IvTP!SMTT("r5")
<1> QED BY <1>3, <1>4, <1>5, <1>6, IvTP!SMTT("r5") DEF IvPairInv

\* Everything except TypeOK, IvWInv(w) and the pair invariant is unchanged when
\* only writer w's local state changes.
LEMMA IvLocalFrame ==
  ASSUME IvInv, NEW w \in Writers,
         UNCHANGED <<manifest, boundary, wal, snapshot, gcType, gcState, gcLastWalId,
                     gcBoundary, gcManifest, auxUsedValues, auxWrittenEntries>>,
         \A u \in Writers \ {w} : IvSame(u),
         TypeOK',
         IvWInv(w)',
         IvOwn(w)' <=> IvOwn(w),
         IvLivePre(w)' /\ ~IvOwn(w)' => IvLivePre(w) /\ IvNext(w)' <= IvNext(w),
         IvOwn(w)' /\ wState'[w] \in IvPost => wState[w] \in IvPost,
         IvLivePost(w)' => IvLivePost(w) /\ IvNext(w)' = IvNext(w)
  PROVE IvInv'
<1>1. ReadLastManifest' = ReadLastManifest /\ LastWalId' = LastWalId /\ LastManifestId' = LastManifestId
  BY IvTP!SMTT("r10") DEF ReadLastManifest, LastWalId, LastManifestId
<1>2. IvManInv'
  BY <1>1, IvTP!SMTT("r10") DEF IvInv, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep
<1>3. IvWalInv'
  BY <1>1, IvTP!SMTT("r10") DEF IvInv, IvWalInv, IvL_Max, IvL_Rep, IvL_NH, IvL_HRange, IvL_HInc, IvL_DH, IvL_WH, IvL_Snap
<1>4. \A gc \in GarbageCollectors : IvGcInv(gc)'
  BY <1>1, IvTP!SMTT("r10") DEF IvInv, IvGcInv
<1>5. \A u \in Writers : IvWInv(u)'
  BY <1>1, IvTP!SMTT("r10") DEF IvInv, IvWInv, IvSame
<1>6. IvPairInv'
  <2>1. LastWalId \in Nat /\ \A u \in Writers : IvNext(u) \in Nat
    BY IvFacts, IvTP!SMTT("r10")
  <2>2. IvNext(w)' \in Nat
    BY IvTP!SMTT("r10") DEF TypeOK, IvNext, IvNextS
  <2> QED BY <1>1, <2>1, <2>2, IvPairFrame, IvTP!SMTT("r10") DEF IvInv
<1> QED BY <1>2, <1>3, <1>4, <1>5, <1>6, IvTP!SMTT("r10") DEF IvInv

\* S-level version of the four per-writer facts needed by IvPairFrame.
IvLoc1(st, man, ep, st2, man2, ep2, lm) == IvOwnS(st2, man2, ep2, lm) <=> IvOwnS(st, man, ep, lm)

IvLoc2(st, ep, man, ld, nx, st2, ep2, man2, ld2, nx2, lm, bmid) ==
  (IvLivePreS(st2, man2, ep2, ld2, lm, bmid) /\ ~IvOwnS(st2, man2, ep2, lm)) =>
     (IvLivePreS(st, man, ep, ld, lm, bmid) /\ IvNextS(st2, nx2) <= IvNextS(st, nx))

IvLoc3(st, man, ep, st2, man2, ep2, lm) == (IvOwnS(st2, man2, ep2, lm) /\ st2 \in IvPost) => st \in IvPost

IvLoc4(st, ep, man, ld, nx, st2, ep2, man2, ld2, nx2, lm) ==
  IvLivePostS(st2, man2, ep2, ld2, lm) =>
     (IvLivePostS(st, man, ep, ld, lm) /\ IvNextS(st2, nx2) = IvNextS(st, nx))

IvLocOK(st, ep, man, ld, nx, st2, ep2, man2, ld2, nx2, lm, bmid) ==
  /\ IvLoc1(st, man, ep, st2, man2, ep2, lm)
  /\ IvLoc2(st, ep, man, ld, nx, st2, ep2, man2, ld2, nx2, lm, bmid)
  /\ IvLoc3(st, man, ep, st2, man2, ep2, lm)
  /\ IvLoc4(st, ep, man, ld, nx, st2, ep2, man2, ld2, nx2, lm)

LEMMA IvLocalStep ==
  ASSUME IvInv, NEW w \in Writers,
         UNCHANGED <<manifest, boundary, wal, snapshot, gcType, gcState, gcLastWalId,
                     gcBoundary, gcManifest, auxUsedValues, auxWrittenEntries>>,
         \A u \in Writers \ {w} : IvSame(u),
         TypeOK',
         IvWInvS(wState'[w], wEpoch'[w], wManifest'[w], wManifestLoad'[w], wNextWalId'[w],
                 wMachineData'[w], wReplayId'[w], ReadLastManifest, LastWalId,
                 boundary.manifestId, wal, snapshot, auxWrittenEntries),
         IvLocOK(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                 wState'[w], wEpoch'[w], wManifest'[w], wManifestLoad'[w], wNextWalId'[w],
                 ReadLastManifest, boundary.manifestId)
  PROVE IvInv'
<1>1. ReadLastManifest' = ReadLastManifest /\ LastWalId' = LastWalId
  BY IvTP!SMTT("r10") DEF ReadLastManifest, LastWalId, LastManifestId
<1>2. IvWInv(w)'
  BY <1>1, IvTP!SMTT("r10") DEF IvWInv
<1>3. /\ IvOwn(w)' <=> IvOwn(w)
      /\ IvLivePre(w)' /\ ~IvOwn(w)' => IvLivePre(w) /\ IvNext(w)' <= IvNext(w)
      /\ IvOwn(w)' /\ wState'[w] \in IvPost => wState[w] \in IvPost
      /\ IvLivePost(w)' => IvLivePost(w) /\ IvNext(w)' = IvNext(w)
  BY <1>1, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvOwn, IvLivePre, IvLivePost, IvNext
<1> QED BY <1>2, <1>3, IvLocalFrame, IvTP!SMTT("r10")

\* The old per-writer invariant of w and the most frequently needed global facts.
LEMMA IvWOld ==
  ASSUME IvInv, NEW w \in Writers
  PROVE IvWInvS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                wMachineData[w], wReplayId[w], ReadLastManifest, LastWalId,
                boundary.manifestId, wal, snapshot, auxWrittenEntries)
  BY IvTP!SMTT("r10") DEF IvInv, IvWInv

\* Typing facts for writer w (from TypeOK) and its manifest.
LEMMA IvWType ==
  ASSUME IvInv, NEW w \in Writers
  PROVE /\ wState[w] \in {IDLE, FIND_NEXT_WAL_ID, CLAIM_EPOCH, CHECK_BOUNDARY, WRITE_FENCE,
                          VALIDATE_BEFORE_RETRY, VALIDATE_BEFORE_REPLAY, VALIDATE_BEFORE_NOT_FOUND,
                          LOAD_SNAPSHOT, REPLAY_WAL, VALIDATE_AFTER_REPLAY, READY, COMMIT_SNAPSHOT, FENCED, NOT_FOUND}
        /\ wEpoch[w] \in Nat
        /\ wManifest[w] \in ManifestType \cup {NIL}
        /\ wManifestLoad[w] \in [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]
        /\ wNextWalId[w] \in Nat
        /\ wMachineData[w] \in Seq(Values)
        /\ wReplayId[w] \in Nat
        /\ wState[w] # IDLE => wManifest[w] \in ManifestType
        /\ auxWrittenEntries \in Seq(HistoryEntryType)
  BY IvWOld, IvTP!SMTT("r10") DEF IvInv, TypeOK, IvWInvS, IvW_NilS, MachineDataType

IvWStates == {IDLE, FIND_NEXT_WAL_ID, CLAIM_EPOCH, CHECK_BOUNDARY, WRITE_FENCE,
              VALIDATE_BEFORE_RETRY, VALIDATE_BEFORE_REPLAY, VALIDATE_BEFORE_NOT_FOUND,
              LOAD_SNAPSHOT, REPLAY_WAL, VALIDATE_AFTER_REPLAY, READY, COMMIT_SNAPSHOT, FENCED, NOT_FOUND}

IvWLocType(st, ep, man, ld, nx, md, rid) ==
  /\ st \in IvWStates /\ ep \in Nat /\ man \in ManifestType \cup {NIL}
  /\ ld \in [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]
  /\ nx \in Nat /\ md \in Seq(Values) /\ rid \in Nat

\* Writer-local step: only writer w's local state changes.
LEMMA IvLocalStep2 ==
  ASSUME IvInv, NEW w \in Writers,
         UNCHANGED <<manifest, boundary, wal, snapshot, gcType, gcState, gcLastWalId,
                     gcBoundary, gcManifest, auxUsedValues, auxWrittenEntries>>,
         wState' = [wState EXCEPT ![w] = wState'[w]],
         wEpoch' = [wEpoch EXCEPT ![w] = wEpoch'[w]],
         wManifest' = [wManifest EXCEPT ![w] = wManifest'[w]],
         wManifestLoad' = [wManifestLoad EXCEPT ![w] = wManifestLoad'[w]],
         wNextWalId' = [wNextWalId EXCEPT ![w] = wNextWalId'[w]],
         wMachineData' = [wMachineData EXCEPT ![w] = wMachineData'[w]],
         wReplayId' = [wReplayId EXCEPT ![w] = wReplayId'[w]],
         IvWLocType(wState'[w], wEpoch'[w], wManifest'[w], wManifestLoad'[w], wNextWalId'[w],
                    wMachineData'[w], wReplayId'[w]),
         IvWInvS(wState'[w], wEpoch'[w], wManifest'[w], wManifestLoad'[w], wNextWalId'[w],
                 wMachineData'[w], wReplayId'[w], ReadLastManifest, LastWalId,
                 boundary.manifestId, wal, snapshot, auxWrittenEntries),
         IvLocOK(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                 wState'[w], wEpoch'[w], wManifest'[w], wManifestLoad'[w], wNextWalId'[w],
                 ReadLastManifest, boundary.manifestId)
  PROVE IvInv'
<1>1. \A u \in Writers \ {w} : IvSame(u)
  BY IvTP!SMTT("r10") DEF IvSame, IvInv, TypeOK
<1>2. TypeOK'
  BY IvTP!SMTT("r10") DEF IvInv, TypeOK, IvWLocType, IvWStates, MachineDataType
<1> QED BY <1>1, <1>2, IvLocalStep, IvTP!SMTT("r10")

LEMMA IvHPhData ==
  ASSUME NEW md \in Seq(Values), NEW rid \in Nat, NEW hist \in Seq(HistoryEntryType), NEW v,
         IvHPh(md, rid, hist),
         \E i \in 1..Len(hist) : hist[i].walId = rid /\ hist[i].value = v,
         \A i, k \in 1..Len(hist) : i < k => hist[i].walId < hist[k].walId
  PROVE IvHPh(Append(md, v), rid + 1, hist)
<1> PICK i0 \in 1..Len(hist) : hist[i0].walId = rid /\ hist[i0].value = v
  BY IvTP!SMTT("r10")
<1>0. \A j \in 1..Len(hist) : hist[j].walId \in Nat
  BY IvTP!SMTT("r10") DEF HistoryEntryType
<1>1. i0 = Len(md) + 1
  <2>1. i0 > Len(md)
    BY <1>0, IvTP!SMTT("r10") DEF IvHPh
  <2>2. ~(i0 > Len(md) + 1)
    <3> SUFFICES ASSUME i0 > Len(md) + 1 PROVE FALSE
      BY IvTP!SMTT("r10")
    <3> DEFINE j == Len(md) + 1
    <3>1. j \in 1..Len(hist) /\ j < i0
      BY IvTP!SMTT("r10") DEF IvHPh
    <3>2. hist[j].walId < hist[i0].walId
      BY <3>1, IvTP!SMTT("r10")
    <3>3. hist[j].walId >= rid
      BY <3>1, IvTP!SMTT("r10") DEF IvHPh
    <3> QED BY <3>2, <3>3, <1>0, <3>1, IvTP!SMTT("r10")
  <2> QED BY <2>1, <2>2, IvTP!SMTT("r10")
<1>2. Len(Append(md, v)) = Len(md) + 1 /\ Append(md, v)[Len(md) + 1] = v
      /\ \A j \in 1..Len(md) : Append(md, v)[j] = md[j]
  BY IvTP!SMTT("r10")
<1>3. \A k \in (Len(md) + 2)..Len(hist) : hist[k].walId >= rid + 1
  <2> SUFFICES ASSUME NEW k \in (Len(md) + 2)..Len(hist) PROVE hist[k].walId >= rid + 1
    BY IvTP!SMTT("r10")
  <2>1. i0 < k /\ k \in 1..Len(hist)
    BY <1>1, IvTP!SMTT("r10")
  <2>2. hist[i0].walId < hist[k].walId
    BY <2>1, IvTP!SMTT("r10")
  <2> QED BY <2>2, <1>0, <2>1, IvTP!SMTT("r10")
<1> QED BY <1>1, <1>2, <1>3, IvTP!SMTT("r10") DEF IvHPh, HistoryEntryType

LEMMA IvHPhFence ==
  ASSUME NEW md \in Seq(Values), NEW rid \in Nat, NEW hist \in Seq(HistoryEntryType),
         IvHPh(md, rid, hist),
         \A i \in 1..Len(hist) : hist[i].walId # rid
  PROVE IvHPh(md, rid + 1, hist)
  BY IvTP!SMTT("r10") DEF IvHPh, HistoryEntryType

\* @@-free description of extending a function by a fresh key.
IvExtF(f, k, m, g) == /\ DOMAIN g = DOMAIN f \cup {k}
                      /\ g[k] = m
                      /\ \A i \in DOMAIN f : g[i] = f[i]

LEMMA IvExtLem == \A f, k, m, g : (k \notin DOMAIN f /\ g = f @@ (k :> m)) => IvExtF(f, k, m, g)
  BY IvTP!Isa DEF IvExtF

IvClaimEpochX(w) ==
    /\ wState[w] = CLAIM_EPOCH
    /\ LET newManifestId == wManifest[w].id + 1
           newManifest == [wManifest[w] EXCEPT !.id = newManifestId, !.writerEpoch = @ + 1]
       IN \/ /\ newManifestId \in DOMAIN manifest
             /\ wState' = [wState EXCEPT ![w] = IDLE]
             /\ UNCHANGED <<manifest, wManifest>>
          \/ /\ newManifestId \notin DOMAIN manifest
             /\ IvExtF(manifest, newManifestId, newManifest, manifest')
             /\ wManifest' = [wManifest EXCEPT ![w] = newManifest]
             /\ wState' = [wState EXCEPT ![w] = CHECK_BOUNDARY]
    /\ UNCHANGED <<gcVars, auxVars, wal, snapshot, boundary, wNextWalId,
                   wEpoch, wManifestLoad, wMachineData, wNextWalId, wReplayId>>

LEMMA IvClaimX == ASSUME NEW w, ClaimEpoch(w) PROVE IvClaimEpochX(w)
  BY IvExtLem, IvTP!Zenon DEF ClaimEpoch, IvClaimEpochX

IvWriteFenceX(w) ==
    /\ wState[w] = WRITE_FENCE
    /\ \/ /\ wNextWalId[w] \in DOMAIN wal
          /\ wState' = [wState EXCEPT ![w] = VALIDATE_BEFORE_RETRY]
          /\ UNCHANGED <<wal, auxWrittenEntries>>
       \/ /\ wNextWalId[w] \notin DOMAIN wal
          /\ IvExtF(wal, wNextWalId[w], [kind |-> FENCE, epoch |-> wEpoch[w]], wal')
          /\ wState' = [wState EXCEPT ![w] = VALIDATE_BEFORE_REPLAY]
    /\ UNCHANGED <<gcVars, auxVars, manifest, snapshot, boundary, wEpoch,
                   wManifest, wManifestLoad, wNextWalId, wMachineData, wNextWalId, wReplayId>>

LEMMA IvWriteFenceXL == ASSUME NEW w, WriteFenceWalEntry(w) PROVE IvWriteFenceX(w)
  BY IvExtLem, IvTP!Zenon DEF WriteFenceWalEntry, IvWriteFenceX

IvAppendX(w, v) ==
    /\ wState[w] = READY
    /\ v \notin auxUsedValues
    /\ \/ /\ wNextWalId[w] \in DOMAIN wal
          /\ wState' = [wState EXCEPT ![w] = FENCED]
          /\ UNCHANGED <<wal, wNextWalId, wMachineData, auxUsedValues, auxWrittenEntries>>
       \/ /\ wNextWalId[w] \notin DOMAIN wal
          /\ IvExtF(wal, wNextWalId[w], [kind |-> DATA, epoch |-> wEpoch[w], value |-> v], wal')
          /\ wNextWalId' = [wNextWalId EXCEPT ![w] = @ + 1]
          /\ wMachineData' = [wMachineData EXCEPT ![w] = Append(@, v)]
          /\ auxUsedValues' = auxUsedValues \union {v}
          /\ auxWrittenEntries' = Append(auxWrittenEntries, [walId |-> wNextWalId[w], value |-> v])
          /\ UNCHANGED wState
    /\ UNCHANGED <<gcVars, manifest, snapshot, boundary,
                   wEpoch, wManifest, wManifestLoad, wReplayId>>

LEMMA IvAppendXL == ASSUME NEW w, NEW v, AppendEntryToWAL(w, v) PROVE IvAppendX(w, v)
  BY IvExtLem, IvTP!Zenon DEF AppendEntryToWAL, IvAppendX

IvWriteSnapshotX(w) ==
    /\ wState[w] = READY
    /\ wMachineData[w] /= <<>>
    /\ wNextWalId[w] - 1 >= wManifest[w].replayAfterWalId - 1
    /\ wNextWalId[w] - 1 \notin DOMAIN snapshot
    /\ IvExtF(snapshot, wNextWalId[w] - 1, wMachineData[w], snapshot')
    /\ wState' = [wState EXCEPT ![w] = COMMIT_SNAPSHOT]
    /\ UNCHANGED <<gcVars, auxVars, wal, manifest, boundary,
                   wEpoch, wManifest, wManifestLoad, wNextWalId, wMachineData, wReplayId>>

LEMMA IvWriteSnapshotXL == ASSUME NEW w, WriteSnapshot(w) PROVE IvWriteSnapshotX(w)
  BY IvExtLem, IvTP!Zenon DEF WriteSnapshot, IvWriteSnapshotX

IvCommitX(w) ==
    /\ wState[w] = COMMIT_SNAPSHOT
    /\ LET snapshotId    == wNextWalId[w] - 1
           newManifestId == wManifest[w].id + 1
           newManifest == [wManifest[w] EXCEPT !.id = newManifestId,
                                               !.replayAfterWalId = snapshotId + 1]
       IN
          \/ /\ newManifestId \in DOMAIN manifest
             /\ wState' = [wState EXCEPT ![w] = FENCED]
             /\ UNCHANGED <<manifest, wManifest>>
          \/ /\ newManifestId \notin DOMAIN manifest
             /\ IvExtF(manifest, newManifestId, newManifest, manifest')
             /\ wManifest' = [wManifest EXCEPT ![w] = newManifest]
             /\ wState' = [wState EXCEPT ![w] = READY]
    /\ UNCHANGED <<gcVars, auxVars, wal, snapshot, boundary, wManifestLoad,
                   wEpoch, wNextWalId, wMachineData, wReplayId>>

LEMMA IvCommitXL == ASSUME NEW w, CommitSnapshot(w) PROVE IvCommitX(w)
  BY IvExtLem, IvTP!Zenon DEF CommitSnapshot, IvCommitX

LEMMA IvLMExt ==
  ASSUME IvInv, NEW k \in Nat, NEW m, k \notin DOMAIN manifest, IvExtF(manifest, k, m, manifest')
  PROVE /\ k > LastManifestId => (LastManifestId' = k /\ ReadLastManifest' = m)
        /\ k < LastManifestId => (LastManifestId' = LastManifestId /\ ReadLastManifest' = ReadLastManifest)
<1>1. /\ DOMAIN manifest \subseteq Nat /\ LastManifestId \in DOMAIN manifest
      /\ \A j \in DOMAIN manifest : j <= LastManifestId /\ LastManifestId \in Nat
  BY IvFacts, IvTP!SMTT("r10")
<1>2. DOMAIN manifest' = DOMAIN manifest \cup {k} /\ manifest'[k] = m
      /\ \A j \in DOMAIN manifest : manifest'[j] = manifest[j]
  BY IvTP!SMTT("r10") DEF IvExtF
<1>3. ASSUME k > LastManifestId PROVE LastManifestId' = k /\ ReadLastManifest' = m
  <2>1. Max(DOMAIN manifest') = k
    <3>1. DOMAIN manifest' \subseteq Int /\ k \in DOMAIN manifest' /\ \A y \in DOMAIN manifest' : y <= k
      BY <1>1, <1>2, <1>3, IvTP!SMTT("r10")
    <3> QED BY <3>1, IvMaxIs, IvTP!SMTT("r10")
  <2> QED BY <2>1, <1>2, IvTP!SMTT("r10") DEF LastManifestId, ReadLastManifest
<1>4. ASSUME k < LastManifestId PROVE LastManifestId' = LastManifestId /\ ReadLastManifest' = ReadLastManifest
  <2>1. Max(DOMAIN manifest') = LastManifestId
    <3>1. DOMAIN manifest' \subseteq Int /\ LastManifestId \in DOMAIN manifest'
          /\ \A y \in DOMAIN manifest' : y <= LastManifestId
      BY <1>1, <1>2, <1>4, IvTP!SMTT("r10")
    <3> QED BY <3>1, IvMaxIs, IvTP!SMTT("r10")
  <2>2. LastManifestId' = LastManifestId
    BY <2>1, IvTP!SMTT("r10") DEF LastManifestId
  <2> QED BY <2>2, <1>1, <1>2, IvTP!SMTT("r10") DEF ReadLastManifest
<1> QED BY <1>3, <1>4, IvTP!SMTT("r10")

LEMMA IvLWExt ==
  ASSUME IvInv, NEW k \in Nat, NEW e, k >= 1, k \notin DOMAIN wal, IvExtF(wal, k, e, wal')
  PROVE /\ k > LastWalId => LastWalId' = k
        /\ k <= LastWalId => LastWalId' = LastWalId
<1>1. /\ DOMAIN wal \subseteq Nat /\ LastWalId \in Nat /\ \A i \in DOMAIN wal : i <= LastWalId
      /\ (DOMAIN wal # {} => LastWalId \in DOMAIN wal)
      /\ (DOMAIN wal = {} => LastWalId = 0)
  BY IvFacts, IvTP!SMTT("r10") DEF LastWalId
<1>2. DOMAIN wal' = DOMAIN wal \cup {k}
  BY IvTP!SMTT("r10") DEF IvExtF
<1>3. ASSUME k > LastWalId PROVE LastWalId' = k
  <2>1. Max(DOMAIN wal') = k
    <3>1. DOMAIN wal' \subseteq Int /\ k \in DOMAIN wal' /\ \A y \in DOMAIN wal' : y <= k
      BY <1>1, <1>2, <1>3, IvTP!SMTT("r10")
    <3> QED BY <3>1, IvMaxIs, IvTP!SMTT("r10")
  <2> QED BY <2>1, <1>2, IvTP!SMTT("r10") DEF LastWalId
<1>4. ASSUME k <= LastWalId PROVE LastWalId' = LastWalId
  <2>1. DOMAIN wal # {} /\ LastWalId \in DOMAIN wal
    BY <1>1, <1>4, IvTP!SMTT("r10")
  <2>2. Max(DOMAIN wal') = LastWalId
    <3>1. DOMAIN wal' \subseteq Int /\ LastWalId \in DOMAIN wal' /\ \A y \in DOMAIN wal' : y <= LastWalId
      BY <1>1, <1>2, <1>4, <2>1, IvTP!SMTT("r10")
    <3> QED BY <3>1, IvMaxIs, IvTP!SMTT("r10")
  <2> QED BY <2>2, <1>2, IvTP!SMTT("r10") DEF LastWalId
<1> QED BY <1>3, <1>4, IvTP!SMTT("r10")

LEMMA IvLMDel ==
  ASSUME IvInv, NEW id \in DOMAIN manifest, id # LastManifestId,
         manifest' = [i \in DOMAIN manifest \ {id} |-> manifest[i]]
  PROVE LastManifestId' = LastManifestId /\ ReadLastManifest' = ReadLastManifest
<1>1. /\ DOMAIN manifest \subseteq Nat /\ LastManifestId \in DOMAIN manifest
      /\ \A j \in DOMAIN manifest : j <= LastManifestId
  BY IvFacts, IvTP!SMTT("r10")
<1>2. Max(DOMAIN manifest') = LastManifestId
  <2>1. DOMAIN manifest' \subseteq Int /\ LastManifestId \in DOMAIN manifest'
        /\ \A y \in DOMAIN manifest' : y <= LastManifestId
    BY <1>1, IvTP!SMTT("r10")
  <2> QED BY <2>1, IvMaxIs, IvTP!SMTT("r10")
<1>3. LastManifestId' = LastManifestId
  BY <1>2, IvTP!SMTT("r10") DEF LastManifestId
<1> QED BY <1>1, <1>3, IvTP!SMTT("r10") DEF ReadLastManifest

LEMMA IvLWDel ==
  ASSUME IvInv, NEW id \in DOMAIN wal, id # LastWalId,
         wal' = [i \in DOMAIN wal \ {id} |-> wal[i]]
  PROVE LastWalId' = LastWalId
<1>1. /\ DOMAIN wal \subseteq Nat /\ LastWalId \in DOMAIN wal
      /\ \A j \in DOMAIN wal : j <= LastWalId
  BY IvFacts, IvTP!SMTT("r10")
<1>2. Max(DOMAIN wal') = LastWalId
  <2>1. DOMAIN wal' \subseteq Int /\ LastWalId \in DOMAIN wal'
        /\ \A y \in DOMAIN wal' : y <= LastWalId
    BY <1>1, IvTP!SMTT("r10")
  <2> QED BY <2>1, IvMaxIs, IvTP!SMTT("r10")
<1> QED BY <1>1, <1>2, IvTP!SMTT("r10") DEF LastWalId

IvGStates == {IDLE, LOAD_BOUNDARY, COMPUTE_BOUNDARY, ADVANCE_BOUNDARY, FIND_LAST_WAL_ID, DELETE, DONE}

IvGLocType(gty, gst, glw, gbd, gman) ==
  /\ gty \in {MANIFEST_GC, WAL_GC, NIL} /\ gst \in IvGStates /\ glw \in Nat
  /\ gbd \in BoundaryType \cup {NIL} /\ gman \in ManifestType \cup {NIL}

\* Only garbage collector gc's local state changes.
LEMMA IvGcLocalStep ==
  ASSUME IvInv, NEW gc \in GarbageCollectors,
         UNCHANGED <<manifest, boundary, wal, snapshot, wState, wEpoch, wManifest, wManifestLoad,
                     wNextWalId, wMachineData, wReplayId, auxUsedValues, auxWrittenEntries>>,
         gcType' = [gcType EXCEPT ![gc] = gcType'[gc]],
         gcState' = [gcState EXCEPT ![gc] = gcState'[gc]],
         gcLastWalId' = [gcLastWalId EXCEPT ![gc] = gcLastWalId'[gc]],
         gcBoundary' = [gcBoundary EXCEPT ![gc] = gcBoundary'[gc]],
         gcManifest' = [gcManifest EXCEPT ![gc] = gcManifest'[gc]],
         IvGLocType(gcType'[gc], gcState'[gc], gcLastWalId'[gc], gcBoundary'[gc], gcManifest'[gc]),
         IvGcInvS(gcState'[gc], gcType'[gc], gcLastWalId'[gc], gcBoundary'[gc], gcManifest'[gc],
                  ReadLastManifest, boundary, LastWalId)
  PROVE IvInv'
<1>1. ReadLastManifest' = ReadLastManifest /\ LastWalId' = LastWalId /\ LastManifestId' = LastManifestId
  BY IvTP!SMTT("r10") DEF ReadLastManifest, LastWalId, LastManifestId
<1>2. TypeOK'
  BY IvTP!SMTT("r10") DEF IvInv, TypeOK, IvGLocType, IvGStates
<1>3. IvManInv' /\ IvWalInv'
  BY <1>1, IvTP!SMTT("r10") DEF IvInv, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep,
     IvWalInv, IvL_Max, IvL_Rep, IvL_NH, IvL_HRange, IvL_HInc, IvL_DH, IvL_WH, IvL_Snap
<1>4. \A g \in GarbageCollectors : IvGcInv(g)'
  BY <1>1, IvTP!SMTT("r10") DEF IvInv, IvGcInv, TypeOK
<1>5. \A u \in Writers : IvWInv(u)'
  BY <1>1, IvTP!SMTT("r10") DEF IvInv, IvWInv
<1>6. IvPairInv'
  <2>1. \A u \in Writers : /\ (IvOwn(u)' <=> IvOwn(u)) /\ (IvLivePre(u)' <=> IvLivePre(u))
                           /\ (IvLivePost(u)' <=> IvLivePost(u)) /\ IvNext(u)' = IvNext(u)
                           /\ wState'[u] = wState[u]
    BY <1>1, IvTP!SMTT("r10") DEF IvOwn, IvLivePre, IvLivePost, IvNext
  <2> QED BY <1>1, <2>1, IvTP!SMTT("r10") DEF IvInv, IvPairInv, IvP_Uniq, IvP_Pre, IvP_Post, IvP_Ex
<1> QED BY <1>2, <1>3, <1>4, <1>5, <1>6, IvTP!SMTT("r10") DEF IvInv

\* Old gc-local invariant, unfolded into its conjuncts.
LEMMA IvGOld ==
  ASSUME IvInv, NEW gc \in GarbageCollectors
  PROVE /\ IvG_TyS(gcState[gc], gcType[gc])
        /\ IvG_ManS(gcState[gc], gcManifest[gc], ReadLastManifest)
        /\ IvG_BndS(gcState[gc], gcBoundary[gc], boundary)
        /\ IvG_AdvS(gcState[gc], gcBoundary[gc], gcManifest[gc])
        /\ IvG_DelS(gcState[gc], gcType[gc], gcBoundary[gc], boundary)
        /\ IvG_LwS(gcLastWalId[gc], LastWalId)
        /\ IvGLocType(gcType[gc], gcState[gc], gcLastWalId[gc], gcBoundary[gc], gcManifest[gc])
  BY IvTP!SMTT("r10") DEF IvInv, IvGcInv, IvGcInvS, TypeOK, IvGLocType, IvGStates

LEMMA IvMaxMan ==
  ASSUME IvInv, NEW gc \in GarbageCollectors, gcManifest[gc] \in ManifestType, gcManifest[gc].id >= 1
  PROVE MaxManifestId(gc) \in Nat /\ MaxManifestId(gc) < gcManifest[gc].id
<1> DEFINE g == gcManifest[gc].id
           S == {id \in DOMAIN manifest : id < g}
<1>0. g \in Nat /\ DOMAIN manifest \subseteq Nat
  BY IvFacts, IvTP!SMTT("r10") DEF ManifestType
<1>1. CASE ~\E id \in DOMAIN manifest : id < g
  BY <1>0, <1>1, IvTP!SMTT("r10") DEF MaxManifestId
<1>2. CASE \E id \in DOMAIN manifest : id < g
  <2>1. S \in SUBSET Nat /\ S # {} /\ \A y \in S : y <= g
    BY <1>0, <1>2, IvTP!SMTT("r10")
  <2>2. \E m \in S : \A y \in S : y <= m
    BY <2>1, <1>0, IvMaxEx, IvTP!SMTT("r10") DEF IvMaxExP
  <2>3. \E id \in DOMAIN manifest : /\ id < g
                                   /\ ~\E id1 \in DOMAIN manifest : id1 < g /\ id1 > id
    BY <2>2, <1>0, IvTP!SMTT("r10")
  <2> QED BY <2>3, <1>0, <1>2, IvTP!SMTT("r10") DEF MaxManifestId
<1> QED BY <1>1, <1>2, IvTP!SMTT("r10")

\* Writer step where only w's locals change, plus possibly: snapshot extended, and
\* manifest changed without changing the last manifest.
LEMMA IvLocalStepG ==
  ASSUME IvInv, NEW w \in Writers,
         UNCHANGED <<boundary, wal, gcType, gcState, gcLastWalId, gcBoundary, gcManifest,
                     auxUsedValues, auxWrittenEntries>>,
         ReadLastManifest' = ReadLastManifest,
         IvManInv',
         \A id \in DOMAIN manifest' : id \in Nat /\ manifest'[id] \in ManifestType,
         \A k \in DOMAIN snapshot : k \in DOMAIN snapshot' /\ snapshot'[k] = snapshot[k],
         \A k \in DOMAIN snapshot' : k \in Nat /\ snapshot'[k] \in Seq(Values),
         wState' = [wState EXCEPT ![w] = wState'[w]],
         wEpoch' = [wEpoch EXCEPT ![w] = wEpoch'[w]],
         wManifest' = [wManifest EXCEPT ![w] = wManifest'[w]],
         wManifestLoad' = [wManifestLoad EXCEPT ![w] = wManifestLoad'[w]],
         wNextWalId' = [wNextWalId EXCEPT ![w] = wNextWalId'[w]],
         wMachineData' = [wMachineData EXCEPT ![w] = wMachineData'[w]],
         wReplayId' = [wReplayId EXCEPT ![w] = wReplayId'[w]],
         IvWLocType(wState'[w], wEpoch'[w], wManifest'[w], wManifestLoad'[w], wNextWalId'[w],
                    wMachineData'[w], wReplayId'[w]),
         IvWInvS(wState'[w], wEpoch'[w], wManifest'[w], wManifestLoad'[w], wNextWalId'[w],
                 wMachineData'[w], wReplayId'[w], ReadLastManifest, LastWalId,
                 boundary.manifestId, wal, snapshot', auxWrittenEntries),
         IvLocOK(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                 wState'[w], wEpoch'[w], wManifest'[w], wManifestLoad'[w], wNextWalId'[w],
                 ReadLastManifest, boundary.manifestId)
  PROVE IvInv'
<1>1. LastWalId' = LastWalId
  BY IvTP!SMTT("r10") DEF LastWalId
<1>2. \A u \in Writers \ {w} : IvSame(u)
  BY IvTP!SMTT("r10") DEF IvSame, IvInv, TypeOK
<1>3. TypeOK'
  BY IvTP!SMTT("r10") DEF IvInv, TypeOK, IvWLocType, IvWStates, MachineDataType
<1>4. IvWalInv'
  <2>1. IvL_Snap'
    BY <1>1, IvTP!SMTT("r10") DEF IvInv, IvWalInv, IvL_Snap
  <2> QED BY <1>1, <2>1, IvTP!SMTT("r10") DEF IvInv, IvWalInv, IvL_Max, IvL_Rep, IvL_NH, IvL_HRange, IvL_HInc, IvL_DH, IvL_WH
<1>5. \A gc \in GarbageCollectors : IvGcInv(gc)'
  BY <1>1, IvTP!SMTT("r10") DEF IvInv, IvGcInv
<1>6. \A u \in Writers : IvWInv(u)'
  <2> SUFFICES ASSUME NEW u \in Writers PROVE IvWInv(u)'
    BY IvTP!SMTT("r10")
  <2>1. CASE u = w
    BY <2>1, <1>1, IvTP!SMTT("r10") DEF IvWInv
  <2>2. CASE u # w
    <3>1. IvWInvS(wState[u], wEpoch[u], wManifest[u], wManifestLoad[u], wNextWalId[u],
                  wMachineData[u], wReplayId[u], ReadLastManifest, LastWalId, boundary.manifestId,
                  wal, snapshot, auxWrittenEntries)
      BY IvWOld, IvTP!SMTT("r10")
    <3>2. IvSame(u)
      BY <1>2, <2>2, IvTP!SMTT("r10")
    <3>3. IvO_CommitS(wState[u], wManifest[u], wEpoch[u], wNextWalId[u], wMachineData[u], ReadLastManifest, snapshot')
      BY <3>1, IvTP!SMTT("r10") DEF IvWInvS, IvO_CommitS
    <3> QED BY <3>1, <3>2, <3>3, <1>1, IvTP!SMTT("r10") DEF IvWInv, IvWInvS, IvSame
  <2> QED BY <2>1, <2>2, IvTP!SMTT("r10")
<1>7. IvPairInv'
  <2>1. /\ IvOwn(w)' <=> IvOwn(w)
        /\ IvLivePre(w)' /\ ~IvOwn(w)' => IvLivePre(w) /\ IvNext(w)' <= IvNext(w)
        /\ IvOwn(w)' /\ wState'[w] \in IvPost => wState[w] \in IvPost
        /\ IvLivePost(w)' => IvLivePost(w) /\ IvNext(w)' = IvNext(w)
    BY IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvOwn, IvLivePre, IvLivePost, IvNext
  <2>2. LastWalId \in Nat /\ \A u \in Writers : IvNext(u) \in Nat
    BY IvFacts, IvTP!SMTT("r10")
  <2>3. IvNext(w)' \in Nat
    BY IvTP!SMTT("r10") DEF IvWLocType, IvNext, IvNextS
  <2> QED BY <1>1, <1>2, <2>1, <2>2, <2>3, IvPairFrame, IvTP!SMTT("r10") DEF IvInv
<1> QED BY <1>3, <1>4, <1>5, <1>6, <1>7, IvTP!SMTT("r10") DEF IvInv

LEMMA IvHPhApp ==
  ASSUME NEW md \in Seq(Values), NEW j \in Int, NEW hist \in Seq(HistoryEntryType), NEW he \in HistoryEntryType,
         IvHPh(md, j, hist), he.walId >= j
  PROVE IvHPh(md, j, Append(hist, he))
  BY IvTP!SMTT("r10") DEF IvHPh, HistoryEntryType

IvOldW(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl, sn, hist) ==
  /\ IvW_NilS(st, man, ld) /\ IvW_ManS(man, lm, lw) /\ IvW_ChkS(ld) /\ IvW_ResetS(st, ld)
  /\ IvW_NPosS(nx) /\ IvW_EpS(st, ep, man, lm) /\ IvW_EpEqS(st, ep, man) /\ IvW_EpValS(st, ep, man, ld)
  /\ IvW_CBS(st, man, lm, bmid) /\ IvW_FenS(st, ep, lm) /\ IvW_NxAS(st, nx, lw) /\ IvW_NxBS(st, nx, lw)
  /\ IvW_ClaimS(st, man, nx) /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wl)
  /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist) /\ IvW_NFS(st, man, ep, ld, lm)
  /\ IvO_ManS(st, man, ep, lm) /\ IvO_RepS(st, man, ep, nx, lm) /\ IvO_FrontS(st, man, ep, nx, lm, lw)
  /\ IvO_ValidS(st, man, ep, ld, lm) /\ IvO_NFS(st, man, ep, lm) /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
  /\ IvO_CommitS(st, man, ep, nx, md, lm, sn) /\ IvW_NotNFS(st)

LEMMA IvOldWEq == \A st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl, sn, hist :
          IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl, sn, hist) <=>
          IvOldW(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl, sn, hist)
  BY IvTP!SMTT("r10") DEF IvWInvS, IvOldW

\* Another writer when the last manifest is replaced by lm2 with a larger id (and not lower epoch).
LEMMA IvOtherLmS ==
  ASSUME NEW st, NEW ep, NEW man, NEW ld, NEW nx, NEW md, NEW rid, NEW lm, NEW lm2, NEW lw, NEW bmid,
         NEW wl, NEW sn, NEW hist,
         IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl, sn, hist),
         lm \in ManifestType, lm2 \in ManifestType, man \in ManifestType \cup {NIL}, NIL \notin ManifestType,
         ep \in Nat, lm2.id = lm.id + 1, lm2.writerEpoch >= lm.writerEpoch,
         ~IvOwnS(st, man, ep, lm2),
         (st = CHECK_BOUNDARY /\ man = lm) => lm2.writerEpoch > lm.writerEpoch
  PROVE IvWInvS(st, ep, man, ld, nx, md, rid, lm2, lw, bmid, wl, sn, hist)
<1>1. IvOldW(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl, sn, hist)
  BY IvOldWEq, IvTP!SMTT("r10")
<1>2. man # lm2
  BY <1>1, IvTP!SMTT("r10") DEF IvOldW, IvW_ManS, ManifestType
<1>3. IvW_ManS(man, lm2, lw)
  BY <1>1, IvTP!SMTT("r10") DEF IvOldW, IvW_ManS, ManifestType
<1>4. IvW_EpS(st, ep, man, lm2) /\ IvW_FenS(st, ep, lm2)
  BY <1>1, IvTP!SMTT("r10") DEF IvOldW, IvW_EpS, IvW_FenS, ManifestType
<1>5. IvW_CBS(st, man, lm2, bmid)
  BY <1>1, IvCodesLem, IvTP!SMTT("r10") DEF IvOldW, IvW_CBS, IvW_NilS, ManifestType, IvCodes
<1>6. IvWillPassS(man, ep, ld, lm2) => IvWillPassS(man, ep, ld, lm)
  BY <1>2, IvTP!SMTT("r10") DEF IvWillPassS
<1>7. IvLivePostS(st, man, ep, ld, lm2) => IvLivePostS(st, man, ep, ld, lm)
  BY <1>6, IvTP!SMTT("r10") DEF IvLivePostS
<1>8. /\ IvW_FrontS(st, man, ep, ld, nx, lm2, lw, wl)
      /\ IvW_HistS(st, man, ep, ld, nx, md, lm2, hist)
      /\ IvW_NFS(st, man, ep, ld, lm2)
  BY <1>1, <1>6, <1>7, IvTP!SMTT("r10") DEF IvOldW, IvW_FrontS, IvW_HistS, IvW_NFS
<1>9. /\ IvO_ManS(st, man, ep, lm2) /\ IvO_RepS(st, man, ep, nx, lm2) /\ IvO_FrontS(st, man, ep, nx, lm2, lw)
      /\ IvO_ValidS(st, man, ep, ld, lm2) /\ IvO_NFS(st, man, ep, lm2)
      /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm2, hist) /\ IvO_CommitS(st, man, ep, nx, md, lm2, sn)
  BY IvTP!SMTT("r10") DEF IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS
<1> QED BY <1>1, <1>3, <1>4, <1>5, <1>8, <1>9, IvOldWEq, IvTP!SMTT("r10") DEF IvOldW

\* Another writer when a FENCE entry is added at k (possibly extending the log by one).
LEMMA IvOtherFenceS ==
  ASSUME NEW st, NEW ep, NEW man, NEW ld, NEW nx, NEW md, NEW rid, NEW lm, NEW lw, NEW bmid,
         NEW wl, NEW sn, NEW hist, NEW lw2, NEW wl2, NEW k, NEW e,
         IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl, sn, hist),
         lw \in Nat, nx \in Nat, man \in ManifestType \cup {NIL}, k \in Nat,
         k \notin DOMAIN wl, IvExtF(wl, k, e, wl2), e.kind = FENCE,
         lw2 = lw \/ (lw2 = lw + 1 /\ k = lw + 1),
         lw2 = lw + 1 => ~(IvOwnS(st, man, ep, lm) /\ st \in IvPost)
  PROVE IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw2, bmid, wl2, sn, hist)
<1>1. IvOldW(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl, sn, hist)
  BY IvOldWEq, IvTP!SMTT("r10")
<1>2. IvW_ManS(man, lm, lw2) /\ IvW_NxAS(st, nx, lw2) /\ IvW_NxBS(st, nx, lw2)
  BY <1>1, IvTP!SMTT("r10") DEF IvOldW, IvW_ManS, IvW_NxAS, IvW_NxBS, ManifestType
<1>3. IvNextS(st, nx) \in Nat
  BY IvTP!SMTT("r10") DEF IvNextS
<1>4. IvW_FrontS(st, man, ep, ld, nx, lm, lw2, wl2)
  BY <1>1, <1>3, IvTP!SMTT("r10") DEF IvOldW, IvW_FrontS, IvExtF
<1>5. IvO_FrontS(st, man, ep, nx, lm, lw2)
  BY <1>1, IvTP!SMTT("r10") DEF IvOldW, IvO_FrontS
<1> QED BY <1>1, <1>2, <1>4, <1>5, IvOldWEq, IvTP!SMTT("r10") DEF IvOldW

\* Another writer when a DATA entry is appended at lw + 1 and recorded in the history.
LEMMA IvOtherAppendS ==
  ASSUME NEW st, NEW ep, NEW man, NEW ld, NEW nx, NEW md, NEW rid, NEW lm, NEW lw, NEW bmid,
         NEW wl, NEW sn, NEW hist, NEW wl2, NEW e, NEW he,
         IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl, sn, hist),
         lw \in Nat, nx \in Nat, md \in Seq(Values), hist \in Seq(HistoryEntryType),
         man \in ManifestType \cup {NIL},
         lw + 1 \notin DOMAIN wl, IvExtF(wl, lw + 1, e, wl2),
         \A i \in DOMAIN wl : i <= lw,
         he \in HistoryEntryType, he.walId = lw + 1,
         ~(IvLivePostS(st, man, ep, ld, lm) /\ IvNextS(st, nx) = lw + 1),
         ~(IvOwnS(st, man, ep, lm) /\ st \in IvPost)
  PROVE IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw + 1, bmid, wl2, sn, Append(hist, he))
<1>1. IvOldW(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl, sn, hist)
  BY IvOldWEq, IvTP!SMTT("r10")
<1>2. IvW_ManS(man, lm, lw + 1) /\ IvW_NxAS(st, nx, lw + 1) /\ IvW_NxBS(st, nx, lw + 1)
  BY <1>1, IvTP!SMTT("r10") DEF IvOldW, IvW_ManS, IvW_NxAS, IvW_NxBS, ManifestType
<1>3. IvNextS(st, nx) \in Nat
  BY IvTP!SMTT("r10") DEF IvNextS
<1>4. IvW_FrontS(st, man, ep, ld, nx, lm, lw + 1, wl2)
  BY <1>1, <1>3, IvTP!SMTT("r10") DEF IvOldW, IvW_FrontS, IvExtF
<1>5. IvW_HistS(st, man, ep, ld, nx, md, lm, Append(hist, he))
  <2> SUFFICES ASSUME \/ st \in {READY, COMMIT_SNAPSHOT}
                      \/ st = VALIDATE_AFTER_REPLAY /\ IvWillPassS(man, ep, ld, lm)
               PROVE IvHPh(md, nx, Append(hist, he))
    BY IvTP!SMTT("r10") DEF IvW_HistS
  <2>1. IvHPh(md, nx, hist)
    BY <1>1, IvTP!SMTT("r10") DEF IvOldW, IvW_HistS
  <2>2. IvLivePostS(st, man, ep, ld, lm) /\ IvNextS(st, nx) = nx
    BY IvCodesLem, IvTP!SMTT("r10") DEF IvLivePostS, IvNextS, IvCodes
  <2>3. nx <= lw
    BY <1>1, <2>2, IvTP!SMTT("r10") DEF IvOldW, IvW_FrontS
  <2> QED BY <2>1, <2>3, IvHPhApp, IvTP!SMTT("r10") DEF HistoryEntryType
<1>6. IvO_FrontS(st, man, ep, nx, lm, lw + 1) /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, Append(hist, he))
  BY IvTP!SMTT("r10") DEF IvO_FrontS, IvO_ReplayS, IvPost
<1> QED BY <1>1, <1>2, <1>4, <1>5, <1>6, IvOldWEq, IvTP!SMTT("r10") DEF IvOldW

LEMMA IvLiveLm ==
  ASSUME NEW st, NEW man, NEW ep, NEW ld, NEW lm, NEW lm2, NEW bmid,
         man # lm2, ~IvOwnS(st, man, ep, lm2)
  PROVE /\ IvWillPassS(man, ep, ld, lm2) => IvWillPassS(man, ep, ld, lm)
        /\ IvLivePreS(st, man, ep, ld, lm2, bmid) => IvLivePreS(st, man, ep, ld, lm, bmid)
        /\ IvLivePostS(st, man, ep, ld, lm2) => IvLivePostS(st, man, ep, ld, lm)
  BY IvTP!SMTT("r10") DEF IvWillPassS, IvLivePreS, IvLivePostS

\* An owner that has written its fence is live at the frontier.
LEMMA IvHPhApp2 ==
  ASSUME NEW md \in Seq(Values), NEW j \in Int, NEW hist \in Seq(HistoryEntryType), NEW v \in Values,
         IvHPh(md, j, hist), \A i \in 1..Len(hist) : hist[i].walId < j
  PROVE IvHPh(Append(md, v), j + 1, Append(hist, [walId |-> j, value |-> v]))
<1>1. Len(md) = Len(hist)
  <2>1. Len(md) <= Len(hist)
    BY IvTP!SMTT("r10") DEF IvHPh
  <2>2. ~(Len(md) < Len(hist))
    <3> SUFFICES ASSUME Len(md) < Len(hist) PROVE FALSE
      BY IvTP!SMTT("r10")
    <3>1. Len(md) + 1 \in (Len(md)+1)..Len(hist) /\ Len(md) + 1 \in 1..Len(hist)
      BY IvTP!SMTT("r10")
    <3>2. hist[Len(md) + 1].walId >= j /\ hist[Len(md) + 1].walId < j
      BY <3>1, IvTP!SMTT("r10") DEF IvHPh
    <3>3. hist[Len(md) + 1].walId \in Nat
      BY <3>1, IvTP!SMTT("r10") DEF HistoryEntryType
    <3> QED BY <3>2, <3>3, IvTP!SMTT("r10")
  <2> QED BY <2>1, <2>2, IvTP!SMTT("r10")
<1> QED BY <1>1, IvTP!SMTT("r10") DEF IvHPh, HistoryEntryType

LEMMA IvLiveNextW ==
  ASSUME IvInv, NEW u \in Writers
  PROVE /\ IvLivePre(u) => IvNext(u) <= LastWalId + 1
        /\ IvLivePost(u) => IvNext(u) <= LastWalId + 1
<1>1. IvWInvS(wState[u], wEpoch[u], wManifest[u], wManifestLoad[u], wNextWalId[u],
              wMachineData[u], wReplayId[u], ReadLastManifest, LastWalId, boundary.manifestId,
              wal, snapshot, auxWrittenEntries)
  BY IvWOld, IvTP!SMTT("r10")
<1>2. wNextWalId[u] \in Nat /\ LastWalId \in Nat /\ \A i \in DOMAIN wal : i <= LastWalId
  BY IvWType, IvFacts, IvTP!SMTT("r10")
<1>3. IvLivePre(u) => IvNext(u) <= LastWalId + 1
  BY <1>1, <1>2, IvCodesLem, IvTP!SMTT("r10") DEF IvLivePre, IvLivePreS, IvNext, IvNextS, IvWInvS, IvW_NxAS, IvW_NxBS, IvCodes
<1>4. IvLivePost(u) => IvNext(u) <= LastWalId + 1
  BY <1>1, <1>2, IvTP!SMTT("r10") DEF IvLivePost, IvNext, IvWInvS, IvW_FrontS, IvNextS
<1> QED BY <1>3, <1>4, IvTP!SMTT("r10")

LEMMA IvOwnPostLiveW ==
  ASSUME IvInv, NEW u \in Writers, IvOwn(u), wState[u] \in IvPost
  PROVE IvLivePost(u) /\ IvNext(u) = LastWalId + 1
<1>1. IvWInvS(wState[u], wEpoch[u], wManifest[u], wManifestLoad[u], wNextWalId[u],
              wMachineData[u], wReplayId[u], ReadLastManifest, LastWalId, boundary.manifestId,
              wal, snapshot, auxWrittenEntries)
  BY IvWOld, IvTP!SMTT("r10")
<1>2. IvOwnS(wState[u], wManifest[u], wEpoch[u], ReadLastManifest)
  BY IvTP!SMTT("r10") DEF IvOwn
<1>3. IvLivePostS(wState[u], wManifest[u], wEpoch[u], wManifestLoad[u], ReadLastManifest)
      /\ IvNextS(wState[u], wNextWalId[u]) = LastWalId + 1
  <2>1. IvNextS(wState[u], wNextWalId[u]) = LastWalId + 1
    BY <1>1, <1>2, IvTP!SMTT("r10") DEF IvWInvS, IvO_FrontS
  <2>2. wState[u] # VALIDATE_BEFORE_NOT_FOUND /\ wManifest[u] = ReadLastManifest
    BY <1>1, <1>2, IvTP!SMTT("r10") DEF IvWInvS, IvO_NFS, IvO_ManS
  <2>3. IvLivePostS(wState[u], wManifest[u], wEpoch[u], wManifestLoad[u], ReadLastManifest)
    BY <1>1, <1>2, <2>2, IvCodesLem, IvTP!SMTT("r10") DEF IvWInvS, IvO_ValidS, IvOwnS, IvPost, IvActive, IvValidate,
       IvLivePostS, IvWillPassS, IvCodes
  <2> QED BY <2>1, <2>3, IvTP!SMTT("r10")
<1> QED BY <1>3, IvTP!SMTT("r10") DEF IvLivePost, IvNext

LEMMA IvStepLoadSnapshot ==
  ASSUME IvInv, NEW w \in Writers, LoadSnapshot(w)
  PROVE IvInv'
<1> DEFINE st == wState[w]  ep == wEpoch[w]  man == wManifest[w]  ld == wManifestLoad[w]
           nx == wNextWalId[w]  md == wMachineData[w]  rid == wReplayId[w]
           st2 == wState'[w]  ep2 == wEpoch'[w]  man2 == wManifest'[w]  ld2 == wManifestLoad'[w]
           nx2 == wNextWalId'[w]  md2 == wMachineData'[w]  rid2 == wReplayId'[w]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
           hist == auxWrittenEntries
           rs == IF man.replayAfterWalId - 1 = 0 THEN <<>> ELSE ReadSnapshot(man.replayAfterWalId - 1)
<1>2. /\ IvW_NilS(st, man, ld)
      /\ IvW_ManS(man, lm, lw)
      /\ IvW_ChkS(ld)
      /\ IvW_ResetS(st, ld)
      /\ IvW_NPosS(nx)
      /\ IvW_EpS(st, ep, man, lm)
      /\ IvW_EpEqS(st, ep, man)
      /\ IvW_EpValS(st, ep, man, ld)
      /\ IvW_CBS(st, man, lm, bmid)
      /\ IvW_FenS(st, ep, lm)
      /\ IvW_NxAS(st, nx, lw)
      /\ IvW_NxBS(st, nx, lw)
      /\ IvW_ClaimS(st, man, nx)
      /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wal)
      /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist)
      /\ IvW_NFS(st, man, ep, ld, lm)
      /\ IvO_ManS(st, man, ep, lm)
      /\ IvO_RepS(st, man, ep, nx, lm)
      /\ IvO_FrontS(st, man, ep, nx, lm, lw)
      /\ IvO_ValidS(st, man, ep, ld, lm)
      /\ IvO_NFS(st, man, ep, lm)
      /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
      /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
      /\ IvW_NotNFS(st)
  BY IvWOld, IvTP!SMTT("r10") DEF IvWInvS
<1>3. /\ IvL_Snap /\ IvL_HRange
      /\ \A k \in DOMAIN snapshot : snapshot[k] \in Seq(Values)
      /\ NIL \notin Seq(Values)
      /\ lm \in ManifestType /\ lm.replayAfterWalId <= lw + 1 /\ lw \in Nat
      /\ hist \in Seq(HistoryEntryType)
      /\ man \in ManifestType /\ man # NIL /\ ep \in Nat /\ nx \in Nat /\ md \in Seq(Values) /\ rid \in Nat
      /\ ld \in [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]
  BY SentinelDomain, IvFacts, IvWType, IvCodesLem, IvTP!SMTT("r10") DEF IvInv, IvWalInv, TypeOK, IvCodes, LoadSnapshot
<1>9. /\ UNCHANGED <<manifest, boundary, wal, snapshot, gcType, gcState, gcLastWalId,
                     gcBoundary, gcManifest, auxUsedValues, auxWrittenEntries>>
      /\ wState' = [wState EXCEPT ![w] = wState'[w]]
      /\ wEpoch' = [wEpoch EXCEPT ![w] = wEpoch'[w]]
      /\ wManifest' = [wManifest EXCEPT ![w] = wManifest'[w]]
      /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] = wManifestLoad'[w]]
      /\ wNextWalId' = [wNextWalId EXCEPT ![w] = wNextWalId'[w]]
      /\ wMachineData' = [wMachineData EXCEPT ![w] = wMachineData'[w]]
      /\ wReplayId' = [wReplayId EXCEPT ![w] = wReplayId'[w]]
  BY <1>3, IvTP!SMTT("r10") DEF LoadSnapshot, IvInv, TypeOK, storeVars, gcVars, auxVars
<1>4. /\ st = LOAD_SNAPSHOT
      /\ \/ rs = NIL /\ st2 = FENCED /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
         \/ rs # NIL /\ st2 = REPLAY_WAL /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = rs /\ rid2 = man.replayAfterWalId
  BY <1>3, IvTP!SMTT("r10") DEF LoadSnapshot, IvInv, TypeOK
<1>5. /\ IvWLocType(st2, ep2, man2, ld2, nx2, md2, rid2)
      /\ IvWInvS(st2, ep2, man2, ld2, nx2, md2, rid2, lm, lw, bmid, wal, snapshot, hist)
      /\ IvLocOK(st, ep, man, ld, nx, st2, ep2, man2, ld2, nx2, lm, bmid)
  <2>1. CASE st = LOAD_SNAPSHOT /\ rs = NIL /\ st2 = FENCED /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_ChkS(ld)
          /\ IvW_NPosS(nx)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_EpS(FENCED, ep, man, lm)
          /\ IvW_EpEqS(FENCED, ep, man)
          /\ IvW_EpValS(FENCED, ep, man, ld)
          /\ IvW_CBS(FENCED, man, lm, bmid)
          /\ IvW_NxAS(FENCED, nx, lw)
          /\ IvW_NxBS(FENCED, nx, lw)
          /\ IvW_ClaimS(FENCED, man, nx)
          /\ IvW_FrontS(FENCED, man, ep, ld, nx, lm, lw, wal)
          /\ IvW_HistS(FENCED, man, ep, ld, nx, md, lm, hist)
          /\ IvW_NFS(FENCED, man, ep, ld, lm)
          /\ IvO_ManS(FENCED, man, ep, lm)
          /\ IvO_RepS(FENCED, man, ep, nx, lm)
          /\ IvO_FrontS(FENCED, man, ep, nx, lm, lw)
          /\ IvO_ValidS(FENCED, man, ep, ld, lm)
          /\ IvO_NFS(FENCED, man, ep, lm)
          /\ IvO_ReplayS(FENCED, man, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(FENCED, man, ep, nx, md, lm, snapshot)
          /\ IvW_NotNFS(FENCED)
      BY <2>1, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(FENCED, man, ld)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ResetS(FENCED, ld)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvW_FenS(FENCED, ep, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_FenS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_EpS, IvO_ManS, IvL_Snap, ReadSnapshot
    <3>6. IvWInvS(FENCED, ep, man, ld, nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, IvTP!SMTT("r10") DEF IvWInvS
    <3>7. IvWLocType(FENCED, ep, man, ld, nx, md, rid)
      BY <2>1, <1>3, IvTP!SMTT("r10") DEF IvWLocType, IvWStates
    <3>8. IvLocOK(st, ep, man, ld, nx, FENCED, ep, man, ld, nx, lm, bmid)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvO_ManS, IvL_Snap, ReadSnapshot
    <3> QED BY <3>6, <3>7, <3>8, <2>1, IvTP!SMTT("r10")
  <2>2. CASE st = LOAD_SNAPSHOT /\ rs # NIL /\ st2 = REPLAY_WAL /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = rs /\ rid2 = man.replayAfterWalId
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_ChkS(ld)
          /\ IvW_NPosS(nx)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_EpValS(REPLAY_WAL, ep, man, ld)
          /\ IvW_CBS(REPLAY_WAL, man, lm, bmid)
          /\ IvW_FenS(REPLAY_WAL, ep, lm)
          /\ IvW_NxAS(REPLAY_WAL, nx, lw)
          /\ IvW_NxBS(REPLAY_WAL, nx, lw)
          /\ IvW_ClaimS(REPLAY_WAL, man, nx)
          /\ IvW_HistS(REPLAY_WAL, man, ep, ld, nx, rs, lm, hist)
          /\ IvW_NFS(REPLAY_WAL, man, ep, ld, lm)
          /\ IvO_RepS(REPLAY_WAL, man, ep, nx, lm)
          /\ IvO_ValidS(REPLAY_WAL, man, ep, ld, lm)
          /\ IvO_NFS(REPLAY_WAL, man, ep, lm)
          /\ IvO_CommitS(REPLAY_WAL, man, ep, nx, rs, lm, snapshot)
          /\ IvW_NotNFS(REPLAY_WAL)
      BY <2>2, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_HistS, IvW_NFS, IvO_RepS, IvO_ValidS, IvO_NFS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(REPLAY_WAL, man, ld)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ResetS(REPLAY_WAL, ld)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvW_EpS(REPLAY_WAL, ep, man, lm)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_EpEqS(REPLAY_WAL, ep, man)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpEqS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>7. IvW_FrontS(REPLAY_WAL, man, ep, ld, nx, lm, lw, wal)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>8. IvO_ManS(REPLAY_WAL, man, ep, lm)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>9. IvO_FrontS(REPLAY_WAL, man, ep, nx, lm, lw)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>10. IvO_ReplayS(REPLAY_WAL, man, ep, nx, rs, man.replayAfterWalId, lm, hist)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ReplayS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvO_ManS, IvO_FrontS, IvL_Snap, IvL_HRange, IvHPh, ReadSnapshot, ManifestType
    <3>11. IvWInvS(REPLAY_WAL, ep, man, ld, nx, rs, man.replayAfterWalId, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, <3>10, IvTP!SMTT("r10") DEF IvWInvS
    <3>12. IvWLocType(REPLAY_WAL, ep, man, ld, nx, rs, man.replayAfterWalId)
      BY <2>2, <1>3, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, ReadSnapshot, ManifestType
    <3>13. IvLocOK(st, ep, man, ld, nx, REPLAY_WAL, ep, man, ld, nx, lm, bmid)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS
    <3> QED BY <3>11, <3>12, <3>13, <2>2, IvTP!SMTT("r10")
  <2> QED BY <1>4, <2>1, <2>2, IvTP!SMTT("r10")
<1> QED BY <1>9, <1>5, IvLocalStep2, IvTP!SMTT("r10")

LEMMA IvStepStartWriter ==
  ASSUME IvInv, NEW w \in Writers, StartWriter(w)
  PROVE IvInv'
<1> DEFINE st == wState[w]  ep == wEpoch[w]  man == wManifest[w]  ld == wManifestLoad[w]
           nx == wNextWalId[w]  md == wMachineData[w]  rid == wReplayId[w]
           st2 == wState'[w]  ep2 == wEpoch'[w]  man2 == wManifest'[w]  ld2 == wManifestLoad'[w]
           nx2 == wNextWalId'[w]  md2 == wMachineData'[w]  rid2 == wReplayId'[w]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
           hist == auxWrittenEntries
<1>2. /\ IvW_NilS(st, man, ld)
      /\ IvW_ManS(man, lm, lw)
      /\ IvW_ChkS(ld)
      /\ IvW_ResetS(st, ld)
      /\ IvW_NPosS(nx)
      /\ IvW_EpS(st, ep, man, lm)
      /\ IvW_EpEqS(st, ep, man)
      /\ IvW_EpValS(st, ep, man, ld)
      /\ IvW_CBS(st, man, lm, bmid)
      /\ IvW_FenS(st, ep, lm)
      /\ IvW_NxAS(st, nx, lw)
      /\ IvW_NxBS(st, nx, lw)
      /\ IvW_ClaimS(st, man, nx)
      /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wal)
      /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist)
      /\ IvW_NFS(st, man, ep, ld, lm)
      /\ IvO_ManS(st, man, ep, lm)
      /\ IvO_RepS(st, man, ep, nx, lm)
      /\ IvO_FrontS(st, man, ep, nx, lm, lw)
      /\ IvO_ValidS(st, man, ep, ld, lm)
      /\ IvO_NFS(st, man, ep, lm)
      /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
      /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
      /\ IvW_NotNFS(st)
  BY IvWOld, IvTP!SMTT("r10") DEF IvWInvS
<1>3. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin WALObjectType /\ NIL \notin Seq(Values)
      /\ bmid \in Nat /\ bmid < lm.id /\ lm.replayAfterWalId >= 1 /\ lm.replayAfterWalId <= lw + 1 /\ lw \in Nat
      /\ ld \in [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]
      /\ man \in ManifestType \cup {NIL} /\ ep \in Nat /\ nx \in Nat /\ md \in Seq(Values) /\ rid \in Nat
      /\ hist \in Seq(HistoryEntryType)
  BY SentinelDomain, IvFacts, IvWType, IvCodesLem, IvTP!SMTT("r10") DEF BoundaryType, IvCodes, StartWriter
<1>9. /\ UNCHANGED <<manifest, boundary, wal, snapshot, gcType, gcState, gcLastWalId,
                     gcBoundary, gcManifest, auxUsedValues, auxWrittenEntries>>
      /\ wState' = [wState EXCEPT ![w] = wState'[w]]
      /\ wEpoch' = [wEpoch EXCEPT ![w] = wEpoch'[w]]
      /\ wManifest' = [wManifest EXCEPT ![w] = wManifest'[w]]
      /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] = wManifestLoad'[w]]
      /\ wNextWalId' = [wNextWalId EXCEPT ![w] = wNextWalId'[w]]
      /\ wMachineData' = [wMachineData EXCEPT ![w] = wMachineData'[w]]
      /\ wReplayId' = [wReplayId EXCEPT ![w] = wReplayId'[w]]
  BY <1>3, IvTP!SMTT("r10") DEF StartWriter, DoRefresh, NeedsManifestLoad, RefreshManifest, ManifestRefreshed, IvResetLoad, IvInv, TypeOK, storeVars, gcVars, auxVars
<1>4. /\ st = IDLE
      /\ \/ ld.loaded = FALSE /\ man # lm /\ st2 = st /\ ep2 = ep /\ man2 = lm /\ ld2 = [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE] /\ nx2 = nx /\ md2 = md /\ rid2 = rid
         \/ ~(ld.loaded = FALSE /\ man # lm) /\ ld.checked = FALSE /\ st2 = st /\ ep2 = ep /\ man2 = man /\ ld2 = [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid] /\ nx2 = nx /\ md2 = md /\ rid2 = rid
         \/ ~(ld.loaded = FALSE /\ man # lm) /\ ld.checked # FALSE /\ ld.valid = FALSE /\ st2 = st /\ ep2 = ep /\ man2 = man /\ ld2 = IvResetLoad /\ nx2 = nx /\ md2 = md /\ rid2 = rid
         \/ ~(ld.loaded = FALSE /\ man # lm) /\ ld.checked # FALSE /\ ld.valid # FALSE /\ st2 = FIND_NEXT_WAL_ID /\ ep2 = ep /\ man2 = man /\ ld2 = IvResetLoad /\ nx2 = nx /\ md2 = md /\ rid2 = rid
  BY <1>3, IvTP!SMTT("r10") DEF StartWriter, DoRefresh, NeedsManifestLoad, RefreshManifest, ManifestRefreshed, IvResetLoad, IvInv, TypeOK
<1>5. /\ IvWLocType(st2, ep2, man2, ld2, nx2, md2, rid2)
      /\ IvWInvS(st2, ep2, man2, ld2, nx2, md2, rid2, lm, lw, bmid, wal, snapshot, hist)
      /\ IvLocOK(st, ep, man, ld, nx, st2, ep2, man2, ld2, nx2, lm, bmid)
  <2>1. CASE st = IDLE /\ ld.loaded = FALSE /\ man # lm /\ st2 = st /\ ep2 = ep /\ man2 = lm /\ ld2 = [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE] /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_NPosS(nx)
          /\ IvW_FenS(st, ep, lm)
          /\ IvW_NxAS(st, nx, lw)
          /\ IvW_NxBS(st, nx, lw)
          /\ IvW_NotNFS(st)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_ResetS(st, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE])
          /\ IvW_EpS(st, ep, lm, lm)
          /\ IvW_EpEqS(st, ep, lm)
          /\ IvW_EpValS(st, ep, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE])
          /\ IvW_CBS(st, lm, lm, bmid)
          /\ IvW_ClaimS(st, lm, nx)
          /\ IvW_FrontS(st, lm, ep, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, lm, lw, wal)
          /\ IvW_HistS(st, lm, ep, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, md, lm, hist)
          /\ IvW_NFS(st, lm, ep, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], lm)
          /\ IvO_ManS(st, lm, ep, lm)
          /\ IvO_RepS(st, lm, ep, nx, lm)
          /\ IvO_FrontS(st, lm, ep, nx, lm, lw)
          /\ IvO_ValidS(st, lm, ep, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], lm)
          /\ IvO_NFS(st, lm, ep, lm)
          /\ IvO_ReplayS(st, lm, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(st, lm, ep, nx, md, lm, snapshot)
      BY <2>1, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(st, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE])
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ManS(lm, lm, lw)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3>5. IvW_ChkS([loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE])
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ChkS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvWInvS(st, ep, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, IvTP!SMTT("r10") DEF IvWInvS
    <3>7. IvWLocType(st, ep, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, md, rid)
      BY <2>1, <1>3, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvResetLoad
    <3>8. IvLocOK(st, ep, man, ld, nx, st, ep, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, lm, bmid)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS
    <3> QED BY <3>6, <3>7, <3>8, <2>1, IvTP!SMTT("r10")
  <2>2. CASE st = IDLE /\ ~(ld.loaded = FALSE /\ man # lm) /\ ld.checked = FALSE /\ st2 = st /\ ep2 = ep /\ man2 = man /\ ld2 = [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid] /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_NPosS(nx)
          /\ IvW_EpS(st, ep, man, lm)
          /\ IvW_EpEqS(st, ep, man)
          /\ IvW_CBS(st, man, lm, bmid)
          /\ IvW_FenS(st, ep, lm)
          /\ IvW_NxAS(st, nx, lw)
          /\ IvW_NxBS(st, nx, lw)
          /\ IvW_ClaimS(st, man, nx)
          /\ IvO_ManS(st, man, ep, lm)
          /\ IvO_RepS(st, man, ep, nx, lm)
          /\ IvO_FrontS(st, man, ep, nx, lm, lw)
          /\ IvO_NFS(st, man, ep, lm)
          /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
          /\ IvW_NotNFS(st)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_ResetS(st, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid])
          /\ IvW_EpValS(st, ep, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid])
          /\ IvW_FrontS(st, man, ep, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, lm, lw, wal)
          /\ IvW_HistS(st, man, ep, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, md, lm, hist)
          /\ IvW_NFS(st, man, ep, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], lm)
          /\ IvO_ValidS(st, man, ep, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], lm)
      BY <2>2, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvW_EpValS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ValidS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(st, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid])
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ChkS([loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid])
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ChkS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvWInvS(st, ep, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, IvTP!SMTT("r10") DEF IvWInvS
    <3>6. IvWLocType(st, ep, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, md, rid)
      BY <2>2, <1>3, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, ManifestType, IvResetLoad
    <3>7. IvLocOK(st, ep, man, ld, nx, st, ep, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, lm, bmid)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS
    <3> QED BY <3>5, <3>6, <3>7, <2>2, IvTP!SMTT("r10")
  <2>3. CASE st = IDLE /\ ~(ld.loaded = FALSE /\ man # lm) /\ ld.checked # FALSE /\ ld.valid = FALSE /\ st2 = st /\ ep2 = ep /\ man2 = man /\ ld2 = IvResetLoad /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_NPosS(nx)
          /\ IvW_EpS(st, ep, man, lm)
          /\ IvW_EpEqS(st, ep, man)
          /\ IvW_CBS(st, man, lm, bmid)
          /\ IvW_FenS(st, ep, lm)
          /\ IvW_NxAS(st, nx, lw)
          /\ IvW_NxBS(st, nx, lw)
          /\ IvW_ClaimS(st, man, nx)
          /\ IvO_ManS(st, man, ep, lm)
          /\ IvO_RepS(st, man, ep, nx, lm)
          /\ IvO_FrontS(st, man, ep, nx, lm, lw)
          /\ IvO_NFS(st, man, ep, lm)
          /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
          /\ IvW_NotNFS(st)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_ResetS(st, IvResetLoad)
          /\ IvW_EpValS(st, ep, man, IvResetLoad)
          /\ IvW_FrontS(st, man, ep, IvResetLoad, nx, lm, lw, wal)
          /\ IvW_HistS(st, man, ep, IvResetLoad, nx, md, lm, hist)
          /\ IvW_NFS(st, man, ep, IvResetLoad, lm)
          /\ IvO_ValidS(st, man, ep, IvResetLoad, lm)
      BY <2>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvW_EpValS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ValidS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(st, man, IvResetLoad)
      BY <2>3, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ChkS(IvResetLoad)
      BY <2>3, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ChkS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvWInvS(st, ep, man, IvResetLoad, nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, IvTP!SMTT("r10") DEF IvWInvS
    <3>6. IvWLocType(st, ep, man, IvResetLoad, nx, md, rid)
      BY <2>3, <1>3, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvResetLoad
    <3>7. IvLocOK(st, ep, man, ld, nx, st, ep, man, IvResetLoad, nx, lm, bmid)
      BY <2>3, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS
    <3> QED BY <3>5, <3>6, <3>7, <2>3, IvTP!SMTT("r10")
  <2>4. CASE st = IDLE /\ ~(ld.loaded = FALSE /\ man # lm) /\ ld.checked # FALSE /\ ld.valid # FALSE /\ st2 = FIND_NEXT_WAL_ID /\ ep2 = ep /\ man2 = man /\ ld2 = IvResetLoad /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_NPosS(nx)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_EpS(FIND_NEXT_WAL_ID, ep, man, lm)
          /\ IvW_EpEqS(FIND_NEXT_WAL_ID, ep, man)
          /\ IvW_EpValS(FIND_NEXT_WAL_ID, ep, man, IvResetLoad)
          /\ IvW_CBS(FIND_NEXT_WAL_ID, man, lm, bmid)
          /\ IvW_FenS(FIND_NEXT_WAL_ID, ep, lm)
          /\ IvW_NxAS(FIND_NEXT_WAL_ID, nx, lw)
          /\ IvW_NxBS(FIND_NEXT_WAL_ID, nx, lw)
          /\ IvW_ClaimS(FIND_NEXT_WAL_ID, man, nx)
          /\ IvW_FrontS(FIND_NEXT_WAL_ID, man, ep, IvResetLoad, nx, lm, lw, wal)
          /\ IvW_HistS(FIND_NEXT_WAL_ID, man, ep, IvResetLoad, nx, md, lm, hist)
          /\ IvW_NFS(FIND_NEXT_WAL_ID, man, ep, IvResetLoad, lm)
          /\ IvO_ManS(FIND_NEXT_WAL_ID, man, ep, lm)
          /\ IvO_RepS(FIND_NEXT_WAL_ID, man, ep, nx, lm)
          /\ IvO_FrontS(FIND_NEXT_WAL_ID, man, ep, nx, lm, lw)
          /\ IvO_ValidS(FIND_NEXT_WAL_ID, man, ep, IvResetLoad, lm)
          /\ IvO_NFS(FIND_NEXT_WAL_ID, man, ep, lm)
          /\ IvO_ReplayS(FIND_NEXT_WAL_ID, man, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(FIND_NEXT_WAL_ID, man, ep, nx, md, lm, snapshot)
          /\ IvW_NotNFS(FIND_NEXT_WAL_ID)
      BY <2>4, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(FIND_NEXT_WAL_ID, man, IvResetLoad)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_ChkS
    <3>4. IvW_ChkS(IvResetLoad)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ChkS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvW_ResetS(FIND_NEXT_WAL_ID, IvResetLoad)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvWInvS(FIND_NEXT_WAL_ID, ep, man, IvResetLoad, nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, IvTP!SMTT("r10") DEF IvWInvS
    <3>7. IvWLocType(FIND_NEXT_WAL_ID, ep, man, IvResetLoad, nx, md, rid)
      BY <2>4, <1>3, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvResetLoad
    <3>8. IvLocOK(st, ep, man, ld, nx, FIND_NEXT_WAL_ID, ep, man, IvResetLoad, nx, lm, bmid)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS
    <3> QED BY <3>6, <3>7, <3>8, <2>4, IvTP!SMTT("r10")
  <2> QED BY <1>4, <2>1, <2>2, <2>3, <2>4, IvTP!SMTT("r10")
<1> QED BY <1>9, <1>5, IvLocalStep2, IvTP!SMTT("r10")

LEMMA IvStepFindNextWalId ==
  ASSUME IvInv, NEW w \in Writers, FindNextWalId(w)
  PROVE IvInv'
<1> DEFINE st == wState[w]  ep == wEpoch[w]  man == wManifest[w]  ld == wManifestLoad[w]
           nx == wNextWalId[w]  md == wMachineData[w]  rid == wReplayId[w]
           st2 == wState'[w]  ep2 == wEpoch'[w]  man2 == wManifest'[w]  ld2 == wManifestLoad'[w]
           nx2 == wNextWalId'[w]  md2 == wMachineData'[w]  rid2 == wReplayId'[w]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
           hist == auxWrittenEntries
<1>2. /\ IvW_NilS(st, man, ld)
      /\ IvW_ManS(man, lm, lw)
      /\ IvW_ChkS(ld)
      /\ IvW_ResetS(st, ld)
      /\ IvW_NPosS(nx)
      /\ IvW_EpS(st, ep, man, lm)
      /\ IvW_EpEqS(st, ep, man)
      /\ IvW_EpValS(st, ep, man, ld)
      /\ IvW_CBS(st, man, lm, bmid)
      /\ IvW_FenS(st, ep, lm)
      /\ IvW_NxAS(st, nx, lw)
      /\ IvW_NxBS(st, nx, lw)
      /\ IvW_ClaimS(st, man, nx)
      /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wal)
      /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist)
      /\ IvW_NFS(st, man, ep, ld, lm)
      /\ IvO_ManS(st, man, ep, lm)
      /\ IvO_RepS(st, man, ep, nx, lm)
      /\ IvO_FrontS(st, man, ep, nx, lm, lw)
      /\ IvO_ValidS(st, man, ep, ld, lm)
      /\ IvO_NFS(st, man, ep, lm)
      /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
      /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
      /\ IvW_NotNFS(st)
  BY IvWOld, IvTP!SMTT("r10") DEF IvWInvS
<1>3. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin WALObjectType /\ NIL \notin Seq(Values)
      /\ bmid \in Nat /\ bmid < lm.id /\ lm.replayAfterWalId >= 1 /\ lm.replayAfterWalId <= lw + 1 /\ lw \in Nat
      /\ ld \in [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]
      /\ man \in ManifestType \cup {NIL} /\ ep \in Nat /\ nx \in Nat /\ md \in Seq(Values) /\ rid \in Nat
      /\ hist \in Seq(HistoryEntryType)
      /\ man \in ManifestType /\ man # NIL
  BY SentinelDomain, IvFacts, IvWType, IvCodesLem, IvTP!SMTT("r10") DEF BoundaryType, IvCodes, FindNextWalId
<1>9. /\ UNCHANGED <<manifest, boundary, wal, snapshot, gcType, gcState, gcLastWalId,
                     gcBoundary, gcManifest, auxUsedValues, auxWrittenEntries>>
      /\ wState' = [wState EXCEPT ![w] = wState'[w]]
      /\ wEpoch' = [wEpoch EXCEPT ![w] = wEpoch'[w]]
      /\ wManifest' = [wManifest EXCEPT ![w] = wManifest'[w]]
      /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] = wManifestLoad'[w]]
      /\ wNextWalId' = [wNextWalId EXCEPT ![w] = wNextWalId'[w]]
      /\ wMachineData' = [wMachineData EXCEPT ![w] = wMachineData'[w]]
      /\ wReplayId' = [wReplayId EXCEPT ![w] = wReplayId'[w]]
  BY <1>3, IvTP!SMTT("r10") DEF FindNextWalId, IvInv, TypeOK, storeVars, gcVars, auxVars
<1>4. /\ st = FIND_NEXT_WAL_ID
      /\ \/ st2 = CLAIM_EPOCH /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = lw + 1 /\ md2 = md /\ rid2 = rid
  BY <1>3, IvTP!SMTT("r10") DEF FindNextWalId, IvInv, TypeOK
<1>5. /\ IvWLocType(st2, ep2, man2, ld2, nx2, md2, rid2)
      /\ IvWInvS(st2, ep2, man2, ld2, nx2, md2, rid2, lm, lw, bmid, wal, snapshot, hist)
      /\ IvLocOK(st, ep, man, ld, nx, st2, ep2, man2, ld2, nx2, lm, bmid)
  <2>1. CASE st = FIND_NEXT_WAL_ID /\ st2 = CLAIM_EPOCH /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = lw + 1 /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_ChkS(ld)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_EpS(CLAIM_EPOCH, ep, man, lm)
          /\ IvW_EpEqS(CLAIM_EPOCH, ep, man)
          /\ IvW_EpValS(CLAIM_EPOCH, ep, man, ld)
          /\ IvW_CBS(CLAIM_EPOCH, man, lm, bmid)
          /\ IvW_FenS(CLAIM_EPOCH, ep, lm)
          /\ IvW_NxBS(CLAIM_EPOCH, lw + 1, lw)
          /\ IvW_FrontS(CLAIM_EPOCH, man, ep, ld, lw + 1, lm, lw, wal)
          /\ IvW_HistS(CLAIM_EPOCH, man, ep, ld, lw + 1, md, lm, hist)
          /\ IvW_NFS(CLAIM_EPOCH, man, ep, ld, lm)
          /\ IvO_ManS(CLAIM_EPOCH, man, ep, lm)
          /\ IvO_RepS(CLAIM_EPOCH, man, ep, lw + 1, lm)
          /\ IvO_FrontS(CLAIM_EPOCH, man, ep, lw + 1, lm, lw)
          /\ IvO_ValidS(CLAIM_EPOCH, man, ep, ld, lm)
          /\ IvO_NFS(CLAIM_EPOCH, man, ep, lm)
          /\ IvO_ReplayS(CLAIM_EPOCH, man, ep, lw + 1, md, rid, lm, hist)
          /\ IvO_CommitS(CLAIM_EPOCH, man, ep, lw + 1, md, lm, snapshot)
          /\ IvW_NotNFS(CLAIM_EPOCH)
      BY <2>1, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxBS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(CLAIM_EPOCH, man, ld)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ResetS(CLAIM_EPOCH, ld)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvW_NPosS(lw + 1)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NPosS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_NxAS(CLAIM_EPOCH, lw + 1, lw)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NxAS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>7. IvW_ClaimS(CLAIM_EPOCH, man, lw + 1)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ClaimS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_ManS, IvW_NilS
    <3>8. IvWInvS(CLAIM_EPOCH, ep, man, ld, lw + 1, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, IvTP!SMTT("r10") DEF IvWInvS
    <3>9. IvWLocType(CLAIM_EPOCH, ep, man, ld, lw + 1, md, rid)
      BY <2>1, <1>3, IvTP!SMTT("r10") DEF IvWLocType, IvWStates
    <3>10. IvLocOK(st, ep, man, ld, nx, CLAIM_EPOCH, ep, man, ld, lw + 1, lm, bmid)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS
    <3> QED BY <3>8, <3>9, <3>10, <2>1, IvTP!SMTT("r10")
  <2> QED BY <1>4, <2>1, IvTP!SMTT("r10")
<1> QED BY <1>9, <1>5, IvLocalStep2, IvTP!SMTT("r10")

LEMMA IvStepCheckBoundary ==
  ASSUME IvInv, NEW w \in Writers, CheckBoundary(w)
  PROVE IvInv'
<1> DEFINE st == wState[w]  ep == wEpoch[w]  man == wManifest[w]  ld == wManifestLoad[w]
           nx == wNextWalId[w]  md == wMachineData[w]  rid == wReplayId[w]
           st2 == wState'[w]  ep2 == wEpoch'[w]  man2 == wManifest'[w]  ld2 == wManifestLoad'[w]
           nx2 == wNextWalId'[w]  md2 == wMachineData'[w]  rid2 == wReplayId'[w]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
           hist == auxWrittenEntries
<1>2. /\ IvW_NilS(st, man, ld)
      /\ IvW_ManS(man, lm, lw)
      /\ IvW_ChkS(ld)
      /\ IvW_ResetS(st, ld)
      /\ IvW_NPosS(nx)
      /\ IvW_EpS(st, ep, man, lm)
      /\ IvW_EpEqS(st, ep, man)
      /\ IvW_EpValS(st, ep, man, ld)
      /\ IvW_CBS(st, man, lm, bmid)
      /\ IvW_FenS(st, ep, lm)
      /\ IvW_NxAS(st, nx, lw)
      /\ IvW_NxBS(st, nx, lw)
      /\ IvW_ClaimS(st, man, nx)
      /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wal)
      /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist)
      /\ IvW_NFS(st, man, ep, ld, lm)
      /\ IvO_ManS(st, man, ep, lm)
      /\ IvO_RepS(st, man, ep, nx, lm)
      /\ IvO_FrontS(st, man, ep, nx, lm, lw)
      /\ IvO_ValidS(st, man, ep, ld, lm)
      /\ IvO_NFS(st, man, ep, lm)
      /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
      /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
      /\ IvW_NotNFS(st)
  BY IvWOld, IvTP!SMTT("r10") DEF IvWInvS
<1>3. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin WALObjectType /\ NIL \notin Seq(Values)
      /\ bmid \in Nat /\ bmid < lm.id /\ lm.replayAfterWalId >= 1 /\ lm.replayAfterWalId <= lw + 1 /\ lw \in Nat
      /\ ld \in [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]
      /\ man \in ManifestType \cup {NIL} /\ ep \in Nat /\ nx \in Nat /\ md \in Seq(Values) /\ rid \in Nat
      /\ hist \in Seq(HistoryEntryType)
      /\ man \in ManifestType /\ man # NIL
  BY SentinelDomain, IvFacts, IvWType, IvCodesLem, IvTP!SMTT("r10") DEF BoundaryType, IvCodes, CheckBoundary
<1>9. /\ UNCHANGED <<manifest, boundary, wal, snapshot, gcType, gcState, gcLastWalId,
                     gcBoundary, gcManifest, auxUsedValues, auxWrittenEntries>>
      /\ wState' = [wState EXCEPT ![w] = wState'[w]]
      /\ wEpoch' = [wEpoch EXCEPT ![w] = wEpoch'[w]]
      /\ wManifest' = [wManifest EXCEPT ![w] = wManifest'[w]]
      /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] = wManifestLoad'[w]]
      /\ wNextWalId' = [wNextWalId EXCEPT ![w] = wNextWalId'[w]]
      /\ wMachineData' = [wMachineData EXCEPT ![w] = wMachineData'[w]]
      /\ wReplayId' = [wReplayId EXCEPT ![w] = wReplayId'[w]]
  BY <1>3, IvTP!SMTT("r10") DEF CheckBoundary, IvInv, TypeOK, storeVars, gcVars, auxVars
<1>4. /\ st = CHECK_BOUNDARY
      /\ \/ man.id <= bmid /\ st2 = IDLE /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
         \/ man.id > bmid /\ st2 = WRITE_FENCE /\ ep2 = man.writerEpoch /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
  BY <1>3, IvTP!SMTT("r10") DEF CheckBoundary, IvInv, TypeOK
<1>5. /\ IvWLocType(st2, ep2, man2, ld2, nx2, md2, rid2)
      /\ IvWInvS(st2, ep2, man2, ld2, nx2, md2, rid2, lm, lw, bmid, wal, snapshot, hist)
      /\ IvLocOK(st, ep, man, ld, nx, st2, ep2, man2, ld2, nx2, lm, bmid)
  <2>1. CASE st = CHECK_BOUNDARY /\ man.id <= bmid /\ st2 = IDLE /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_ChkS(ld)
          /\ IvW_NPosS(nx)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_ResetS(IDLE, ld)
          /\ IvW_EpS(IDLE, ep, man, lm)
          /\ IvW_EpEqS(IDLE, ep, man)
          /\ IvW_EpValS(IDLE, ep, man, ld)
          /\ IvW_CBS(IDLE, man, lm, bmid)
          /\ IvW_FenS(IDLE, ep, lm)
          /\ IvW_NxAS(IDLE, nx, lw)
          /\ IvW_NxBS(IDLE, nx, lw)
          /\ IvW_ClaimS(IDLE, man, nx)
          /\ IvW_FrontS(IDLE, man, ep, ld, nx, lm, lw, wal)
          /\ IvW_HistS(IDLE, man, ep, ld, nx, md, lm, hist)
          /\ IvW_NFS(IDLE, man, ep, ld, lm)
          /\ IvO_ManS(IDLE, man, ep, lm)
          /\ IvO_RepS(IDLE, man, ep, nx, lm)
          /\ IvO_FrontS(IDLE, man, ep, nx, lm, lw)
          /\ IvO_ValidS(IDLE, man, ep, ld, lm)
          /\ IvO_NFS(IDLE, man, ep, lm)
          /\ IvO_ReplayS(IDLE, man, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(IDLE, man, ep, nx, md, lm, snapshot)
          /\ IvW_NotNFS(IDLE)
      BY <2>1, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(IDLE, man, ld)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvWInvS(IDLE, ep, man, ld, nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, IvTP!SMTT("r10") DEF IvWInvS
    <3>5. IvWLocType(IDLE, ep, man, ld, nx, md, rid)
      BY <2>1, <1>3, IvTP!SMTT("r10") DEF IvWLocType, IvWStates
    <3>6. IvLocOK(st, ep, man, ld, nx, IDLE, ep, man, ld, nx, lm, bmid)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, ManifestType
    <3> QED BY <3>4, <3>5, <3>6, <2>1, IvTP!SMTT("r10")
  <2>2. CASE st = CHECK_BOUNDARY /\ man.id > bmid /\ st2 = WRITE_FENCE /\ ep2 = man.writerEpoch /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_ChkS(ld)
          /\ IvW_NPosS(nx)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_EpValS(WRITE_FENCE, man.writerEpoch, man, ld)
          /\ IvW_CBS(WRITE_FENCE, man, lm, bmid)
          /\ IvW_FenS(WRITE_FENCE, man.writerEpoch, lm)
          /\ IvW_NxBS(WRITE_FENCE, nx, lw)
          /\ IvW_ClaimS(WRITE_FENCE, man, nx)
          /\ IvW_FrontS(WRITE_FENCE, man, man.writerEpoch, ld, nx, lm, lw, wal)
          /\ IvW_HistS(WRITE_FENCE, man, man.writerEpoch, ld, nx, md, lm, hist)
          /\ IvW_NFS(WRITE_FENCE, man, man.writerEpoch, ld, lm)
          /\ IvO_FrontS(WRITE_FENCE, man, man.writerEpoch, nx, lm, lw)
          /\ IvO_ValidS(WRITE_FENCE, man, man.writerEpoch, ld, lm)
          /\ IvO_NFS(WRITE_FENCE, man, man.writerEpoch, lm)
          /\ IvO_ReplayS(WRITE_FENCE, man, man.writerEpoch, nx, md, rid, lm, hist)
          /\ IvO_CommitS(WRITE_FENCE, man, man.writerEpoch, nx, md, lm, snapshot)
          /\ IvW_NotNFS(WRITE_FENCE)
      BY <2>2, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(WRITE_FENCE, man, ld)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ResetS(WRITE_FENCE, ld)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvW_EpS(WRITE_FENCE, man.writerEpoch, man, lm)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_CBS, ManifestType
    <3>6. IvW_EpEqS(WRITE_FENCE, man.writerEpoch, man)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpEqS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>7. IvW_NxAS(WRITE_FENCE, nx, lw)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NxAS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>8. IvO_ManS(WRITE_FENCE, man, man.writerEpoch, lm)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_CBS
    <3>9. IvO_RepS(WRITE_FENCE, man, man.writerEpoch, nx, lm)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_RepS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_CBS
    <3>10. IvWInvS(WRITE_FENCE, man.writerEpoch, man, ld, nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, IvTP!SMTT("r10") DEF IvWInvS
    <3>11. IvWLocType(WRITE_FENCE, man.writerEpoch, man, ld, nx, md, rid)
      BY <2>2, <1>3, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, ManifestType
    <3>12. IvLocOK(st, ep, man, ld, nx, WRITE_FENCE, man.writerEpoch, man, ld, nx, lm, bmid)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvW_CBS
    <3> QED BY <3>10, <3>11, <3>12, <2>2, IvTP!SMTT("r10")
  <2> QED BY <1>4, <2>1, <2>2, IvTP!SMTT("r10")
<1> QED BY <1>9, <1>5, IvLocalStep2, IvTP!SMTT("r10")

LEMMA IvStepValRetry ==
  ASSUME IvInv, NEW w \in Writers, ValidateEpochBeforeWalFenceRetry(w)
  PROVE IvInv'
<1> DEFINE st == wState[w]  ep == wEpoch[w]  man == wManifest[w]  ld == wManifestLoad[w]
           nx == wNextWalId[w]  md == wMachineData[w]  rid == wReplayId[w]
           st2 == wState'[w]  ep2 == wEpoch'[w]  man2 == wManifest'[w]  ld2 == wManifestLoad'[w]
           nx2 == wNextWalId'[w]  md2 == wMachineData'[w]  rid2 == wReplayId'[w]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
           hist == auxWrittenEntries
<1>2. /\ IvW_NilS(st, man, ld)
      /\ IvW_ManS(man, lm, lw)
      /\ IvW_ChkS(ld)
      /\ IvW_ResetS(st, ld)
      /\ IvW_NPosS(nx)
      /\ IvW_EpS(st, ep, man, lm)
      /\ IvW_EpEqS(st, ep, man)
      /\ IvW_EpValS(st, ep, man, ld)
      /\ IvW_CBS(st, man, lm, bmid)
      /\ IvW_FenS(st, ep, lm)
      /\ IvW_NxAS(st, nx, lw)
      /\ IvW_NxBS(st, nx, lw)
      /\ IvW_ClaimS(st, man, nx)
      /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wal)
      /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist)
      /\ IvW_NFS(st, man, ep, ld, lm)
      /\ IvO_ManS(st, man, ep, lm)
      /\ IvO_RepS(st, man, ep, nx, lm)
      /\ IvO_FrontS(st, man, ep, nx, lm, lw)
      /\ IvO_ValidS(st, man, ep, ld, lm)
      /\ IvO_NFS(st, man, ep, lm)
      /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
      /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
      /\ IvW_NotNFS(st)
  BY IvWOld, IvTP!SMTT("r10") DEF IvWInvS
<1>3. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin WALObjectType /\ NIL \notin Seq(Values)
      /\ bmid \in Nat /\ bmid < lm.id /\ lm.replayAfterWalId >= 1 /\ lm.replayAfterWalId <= lw + 1 /\ lw \in Nat
      /\ ld \in [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]
      /\ man \in ManifestType \cup {NIL} /\ ep \in Nat /\ nx \in Nat /\ md \in Seq(Values) /\ rid \in Nat
      /\ hist \in Seq(HistoryEntryType)
      /\ man \in ManifestType /\ man # NIL
      /\ ep <= man.writerEpoch
  BY SentinelDomain, IvFacts, IvWType, IvCodesLem, <1>2, IvTP!SMTT("r10") DEF BoundaryType, IvCodes, ValidateEpochBeforeWalFenceRetry, IvW_EpS, IvActive
<1>9. /\ UNCHANGED <<manifest, boundary, wal, snapshot, gcType, gcState, gcLastWalId,
                     gcBoundary, gcManifest, auxUsedValues, auxWrittenEntries>>
      /\ wState' = [wState EXCEPT ![w] = wState'[w]]
      /\ wEpoch' = [wEpoch EXCEPT ![w] = wEpoch'[w]]
      /\ wManifest' = [wManifest EXCEPT ![w] = wManifest'[w]]
      /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] = wManifestLoad'[w]]
      /\ wNextWalId' = [wNextWalId EXCEPT ![w] = wNextWalId'[w]]
      /\ wMachineData' = [wMachineData EXCEPT ![w] = wMachineData'[w]]
      /\ wReplayId' = [wReplayId EXCEPT ![w] = wReplayId'[w]]
  BY <1>3, IvTP!SMTT("r10") DEF ValidateEpochBeforeWalFenceRetry, DoRefresh, NeedsManifestLoad, RefreshManifest, ManifestRefreshed, IvResetLoad, IvInv, TypeOK, storeVars, gcVars, auxVars
<1>4. /\ st = VALIDATE_BEFORE_RETRY
      /\ \/ ld.loaded = FALSE /\ man # lm /\ st2 = st /\ ep2 = ep /\ man2 = lm /\ ld2 = [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE] /\ nx2 = nx /\ md2 = md /\ rid2 = rid
         \/ ~(ld.loaded = FALSE /\ man # lm) /\ ld.checked = FALSE /\ st2 = st /\ ep2 = ep /\ man2 = man /\ ld2 = [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid] /\ nx2 = nx /\ md2 = md /\ rid2 = rid
         \/ ~(ld.loaded = FALSE /\ man # lm) /\ ~(ld.checked = FALSE) /\ (ld.valid = FALSE \/ ep < man.writerEpoch) /\ st2 = FENCED /\ ep2 = ep /\ man2 = man /\ ld2 = IvResetLoad /\ nx2 = nx /\ md2 = md /\ rid2 = rid
         \/ ~(ld.loaded = FALSE /\ man # lm) /\ ~(ld.checked = FALSE) /\ ld.valid /\ ep = man.writerEpoch /\ st2 = WRITE_FENCE /\ ep2 = ep /\ man2 = man /\ ld2 = IvResetLoad /\ nx2 = nx + 1 /\ md2 = md /\ rid2 = rid
  BY <1>3, IvTP!SMTT("r10") DEF ValidateEpochBeforeWalFenceRetry, DoRefresh, NeedsManifestLoad, RefreshManifest, ManifestRefreshed, IvResetLoad, IvInv, TypeOK
<1>5. /\ IvWLocType(st2, ep2, man2, ld2, nx2, md2, rid2)
      /\ IvWInvS(st2, ep2, man2, ld2, nx2, md2, rid2, lm, lw, bmid, wal, snapshot, hist)
      /\ IvLocOK(st, ep, man, ld, nx, st2, ep2, man2, ld2, nx2, lm, bmid)
  <2>1. CASE st = VALIDATE_BEFORE_RETRY /\ ld.loaded = FALSE /\ man # lm /\ st2 = st /\ ep2 = ep /\ man2 = lm /\ ld2 = [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE] /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_NPosS(nx)
          /\ IvW_FenS(st, ep, lm)
          /\ IvW_NxAS(st, nx, lw)
          /\ IvW_NxBS(st, nx, lw)
          /\ IvW_NotNFS(st)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_ResetS(st, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE])
          /\ IvW_EpEqS(st, ep, lm)
          /\ IvW_CBS(st, lm, lm, bmid)
          /\ IvW_ClaimS(st, lm, nx)
          /\ IvW_FrontS(st, lm, ep, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, lm, lw, wal)
          /\ IvW_HistS(st, lm, ep, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, md, lm, hist)
          /\ IvW_NFS(st, lm, ep, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], lm)
          /\ IvO_FrontS(st, lm, ep, nx, lm, lw)
          /\ IvO_NFS(st, lm, ep, lm)
          /\ IvO_ReplayS(st, lm, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(st, lm, ep, nx, md, lm, snapshot)
      BY <2>1, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvW_EpEqS, IvW_CBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_FrontS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(st, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE])
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ManS(lm, lm, lw)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3>5. IvW_ChkS([loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE])
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ChkS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_EpS(st, ep, lm, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>7. IvW_EpValS(st, ep, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE])
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpValS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>8. IvO_ManS(st, lm, ep, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>9. IvO_RepS(st, lm, ep, nx, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_RepS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>10. IvO_ValidS(st, lm, ep, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ValidS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>11. IvWInvS(st, ep, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, <3>10, IvTP!SMTT("r10") DEF IvWInvS
    <3>12. IvWLocType(st, ep, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, md, rid)
      BY <2>1, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes, ManifestType
    <3>13. IvLocOK(st, ep, man, ld, nx, st, ep, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, lm, bmid)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3> QED BY <3>11, <3>12, <3>13, <2>1, IvTP!SMTT("r10")
  <2>2. CASE st = VALIDATE_BEFORE_RETRY /\ ~(ld.loaded = FALSE /\ man # lm) /\ ld.checked = FALSE /\ st2 = st /\ ep2 = ep /\ man2 = man /\ ld2 = [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid] /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_NPosS(nx)
          /\ IvW_EpS(st, ep, man, lm)
          /\ IvW_EpEqS(st, ep, man)
          /\ IvW_CBS(st, man, lm, bmid)
          /\ IvW_FenS(st, ep, lm)
          /\ IvW_NxAS(st, nx, lw)
          /\ IvW_NxBS(st, nx, lw)
          /\ IvW_ClaimS(st, man, nx)
          /\ IvO_ManS(st, man, ep, lm)
          /\ IvO_RepS(st, man, ep, nx, lm)
          /\ IvO_FrontS(st, man, ep, nx, lm, lw)
          /\ IvO_NFS(st, man, ep, lm)
          /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
          /\ IvW_NotNFS(st)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_ResetS(st, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid])
          /\ IvW_FrontS(st, man, ep, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, lm, lw, wal)
          /\ IvW_HistS(st, man, ep, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, md, lm, hist)
          /\ IvW_NFS(st, man, ep, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], lm)
      BY <2>2, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvW_FrontS, IvW_HistS, IvW_NFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(st, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid])
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ChkS([loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid])
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ChkS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvW_EpValS(st, ep, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid])
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpValS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvO_ValidS(st, man, ep, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], lm)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ValidS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvO_ManS, ManifestType
    <3>7. IvWInvS(st, ep, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, IvTP!SMTT("r10") DEF IvWInvS
    <3>8. IvWLocType(st, ep, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, md, rid)
      BY <2>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes, ManifestType
    <3>9. IvLocOK(st, ep, man, ld, nx, st, ep, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, lm, bmid)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3> QED BY <3>7, <3>8, <3>9, <2>2, IvTP!SMTT("r10")
  <2>3. CASE st = VALIDATE_BEFORE_RETRY /\ ~(ld.loaded = FALSE /\ man # lm) /\ ~(ld.checked = FALSE) /\ (ld.valid = FALSE \/ ep < man.writerEpoch) /\ st2 = FENCED /\ ep2 = ep /\ man2 = man /\ ld2 = IvResetLoad /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_NPosS(nx)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_EpS(FENCED, ep, man, lm)
          /\ IvW_EpEqS(FENCED, ep, man)
          /\ IvW_EpValS(FENCED, ep, man, IvResetLoad)
          /\ IvW_CBS(FENCED, man, lm, bmid)
          /\ IvW_NxAS(FENCED, nx, lw)
          /\ IvW_NxBS(FENCED, nx, lw)
          /\ IvW_ClaimS(FENCED, man, nx)
          /\ IvW_FrontS(FENCED, man, ep, IvResetLoad, nx, lm, lw, wal)
          /\ IvW_HistS(FENCED, man, ep, IvResetLoad, nx, md, lm, hist)
          /\ IvW_NFS(FENCED, man, ep, IvResetLoad, lm)
          /\ IvO_ManS(FENCED, man, ep, lm)
          /\ IvO_RepS(FENCED, man, ep, nx, lm)
          /\ IvO_FrontS(FENCED, man, ep, nx, lm, lw)
          /\ IvO_ValidS(FENCED, man, ep, IvResetLoad, lm)
          /\ IvO_NFS(FENCED, man, ep, lm)
          /\ IvO_ReplayS(FENCED, man, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(FENCED, man, ep, nx, md, lm, snapshot)
          /\ IvW_NotNFS(FENCED)
      BY <2>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(FENCED, man, IvResetLoad)
      BY <2>3, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ChkS(IvResetLoad)
      BY <2>3, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ChkS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvW_ResetS(FENCED, IvResetLoad)
      BY <2>3, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_FenS(FENCED, ep, lm)
      BY <2>3, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_FenS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_EpS, IvO_ManS, IvO_ValidS, ManifestType
    <3>7. IvWInvS(FENCED, ep, man, IvResetLoad, nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, IvTP!SMTT("r10") DEF IvWInvS
    <3>8. IvWLocType(FENCED, ep, man, IvResetLoad, nx, md, rid)
      BY <2>3, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes, IvResetLoad
    <3>10. IvLoc1(st, man, ep, FENCED, man, ep, lm)
      BY <2>3, <1>2, <1>3, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc1, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_FenS, IvW_EpS, ManifestType
    <3>11. IvLoc2(st, ep, man, ld, nx, FENCED, ep, man, IvResetLoad, nx, lm, bmid)
      BY <2>3, <1>2, <1>3, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc2, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_FenS, IvW_EpS, ManifestType
    <3>12. IvLoc3(st, man, ep, FENCED, man, ep, lm)
      BY <2>3, <1>2, <1>3, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc3, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_FenS, IvW_EpS, ManifestType
    <3>13. IvLoc4(st, ep, man, ld, nx, FENCED, ep, man, IvResetLoad, nx, lm)
      BY <2>3, <1>2, <1>3, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_FenS, IvW_EpS, ManifestType
    <3>9. IvLocOK(st, ep, man, ld, nx, FENCED, ep, man, IvResetLoad, nx, lm, bmid)
      BY <3>10, <3>11, <3>12, <3>13, IvTP!SMTT("r10") DEF IvLocOK
    <3> QED BY <3>7, <3>8, <3>9, <2>3, IvTP!SMTT("r10")
  <2>4. CASE st = VALIDATE_BEFORE_RETRY /\ ~(ld.loaded = FALSE /\ man # lm) /\ ~(ld.checked = FALSE) /\ ld.valid /\ ep = man.writerEpoch /\ st2 = WRITE_FENCE /\ ep2 = ep /\ man2 = man /\ ld2 = IvResetLoad /\ nx2 = nx + 1 /\ md2 = md /\ rid2 = rid
    <3>1. IvW_ManS(man, lm, lw)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_EpValS(WRITE_FENCE, ep, man, IvResetLoad)
          /\ IvW_CBS(WRITE_FENCE, man, lm, bmid)
          /\ IvW_FenS(WRITE_FENCE, ep, lm)
          /\ IvW_NxBS(WRITE_FENCE, nx + 1, lw)
          /\ IvW_ClaimS(WRITE_FENCE, man, nx + 1)
          /\ IvW_FrontS(WRITE_FENCE, man, ep, IvResetLoad, nx + 1, lm, lw, wal)
          /\ IvW_HistS(WRITE_FENCE, man, ep, IvResetLoad, nx + 1, md, lm, hist)
          /\ IvW_NFS(WRITE_FENCE, man, ep, IvResetLoad, lm)
          /\ IvO_FrontS(WRITE_FENCE, man, ep, nx + 1, lm, lw)
          /\ IvO_ValidS(WRITE_FENCE, man, ep, IvResetLoad, lm)
          /\ IvO_NFS(WRITE_FENCE, man, ep, lm)
          /\ IvO_ReplayS(WRITE_FENCE, man, ep, nx + 1, md, rid, lm, hist)
          /\ IvO_CommitS(WRITE_FENCE, man, ep, nx + 1, md, lm, snapshot)
          /\ IvW_NotNFS(WRITE_FENCE)
      BY <2>4, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(WRITE_FENCE, man, IvResetLoad)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ChkS(IvResetLoad)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ChkS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvW_ResetS(WRITE_FENCE, IvResetLoad)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_NPosS(nx + 1)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NPosS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>7. IvW_EpS(WRITE_FENCE, ep, man, lm)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>8. IvW_EpEqS(WRITE_FENCE, ep, man)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpEqS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>9. IvW_NxAS(WRITE_FENCE, nx + 1, lw)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NxAS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_NxBS
    <3>10. IvO_ManS(WRITE_FENCE, man, ep, lm)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>11. IvO_RepS(WRITE_FENCE, man, ep, nx + 1, lm)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_RepS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3>12. IvWInvS(WRITE_FENCE, ep, man, IvResetLoad, nx + 1, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, <3>10, <3>11, IvTP!SMTT("r10") DEF IvWInvS
    <3>13. IvWLocType(WRITE_FENCE, ep, man, IvResetLoad, nx + 1, md, rid)
      BY <2>4, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes, IvResetLoad
    <3>14. IvLocOK(st, ep, man, ld, nx, WRITE_FENCE, ep, man, IvResetLoad, nx + 1, lm, bmid)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3> QED BY <3>12, <3>13, <3>14, <2>4, IvTP!SMTT("r10")
  <2> QED BY <1>4, <2>1, <2>2, <2>3, <2>4, IvTP!SMTT("r10")
<1> QED BY <1>9, <1>5, IvLocalStep2, IvTP!SMTT("r10")

LEMMA IvStepValReplay ==
  ASSUME IvInv, NEW w \in Writers, ValidateEpochBeforeReplay(w)
  PROVE IvInv'
<1> DEFINE st == wState[w]  ep == wEpoch[w]  man == wManifest[w]  ld == wManifestLoad[w]
           nx == wNextWalId[w]  md == wMachineData[w]  rid == wReplayId[w]
           st2 == wState'[w]  ep2 == wEpoch'[w]  man2 == wManifest'[w]  ld2 == wManifestLoad'[w]
           nx2 == wNextWalId'[w]  md2 == wMachineData'[w]  rid2 == wReplayId'[w]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
           hist == auxWrittenEntries
<1>2. /\ IvW_NilS(st, man, ld)
      /\ IvW_ManS(man, lm, lw)
      /\ IvW_ChkS(ld)
      /\ IvW_ResetS(st, ld)
      /\ IvW_NPosS(nx)
      /\ IvW_EpS(st, ep, man, lm)
      /\ IvW_EpEqS(st, ep, man)
      /\ IvW_EpValS(st, ep, man, ld)
      /\ IvW_CBS(st, man, lm, bmid)
      /\ IvW_FenS(st, ep, lm)
      /\ IvW_NxAS(st, nx, lw)
      /\ IvW_NxBS(st, nx, lw)
      /\ IvW_ClaimS(st, man, nx)
      /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wal)
      /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist)
      /\ IvW_NFS(st, man, ep, ld, lm)
      /\ IvO_ManS(st, man, ep, lm)
      /\ IvO_RepS(st, man, ep, nx, lm)
      /\ IvO_FrontS(st, man, ep, nx, lm, lw)
      /\ IvO_ValidS(st, man, ep, ld, lm)
      /\ IvO_NFS(st, man, ep, lm)
      /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
      /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
      /\ IvW_NotNFS(st)
  BY IvWOld, IvTP!SMTT("r10") DEF IvWInvS
<1>3. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin WALObjectType /\ NIL \notin Seq(Values)
      /\ bmid \in Nat /\ bmid < lm.id /\ lm.replayAfterWalId >= 1 /\ lm.replayAfterWalId <= lw + 1 /\ lw \in Nat
      /\ ld \in [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]
      /\ man \in ManifestType \cup {NIL} /\ ep \in Nat /\ nx \in Nat /\ md \in Seq(Values) /\ rid \in Nat
      /\ hist \in Seq(HistoryEntryType)
      /\ man \in ManifestType /\ man # NIL
      /\ ep <= man.writerEpoch
  BY SentinelDomain, IvFacts, IvWType, IvCodesLem, <1>2, IvTP!SMTT("r10") DEF BoundaryType, IvCodes, ValidateEpochBeforeReplay, IvW_EpS, IvActive
<1>9. /\ UNCHANGED <<manifest, boundary, wal, snapshot, gcType, gcState, gcLastWalId,
                     gcBoundary, gcManifest, auxUsedValues, auxWrittenEntries>>
      /\ wState' = [wState EXCEPT ![w] = wState'[w]]
      /\ wEpoch' = [wEpoch EXCEPT ![w] = wEpoch'[w]]
      /\ wManifest' = [wManifest EXCEPT ![w] = wManifest'[w]]
      /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] = wManifestLoad'[w]]
      /\ wNextWalId' = [wNextWalId EXCEPT ![w] = wNextWalId'[w]]
      /\ wMachineData' = [wMachineData EXCEPT ![w] = wMachineData'[w]]
      /\ wReplayId' = [wReplayId EXCEPT ![w] = wReplayId'[w]]
  BY <1>3, IvTP!SMTT("r10") DEF ValidateEpochBeforeReplay, DoRefresh, NeedsManifestLoad, RefreshManifest, ManifestRefreshed, IvResetLoad, IvInv, TypeOK, storeVars, gcVars, auxVars
<1>4. /\ st = VALIDATE_BEFORE_REPLAY
      /\ \/ ld.loaded = FALSE /\ man # lm /\ st2 = st /\ ep2 = ep /\ man2 = lm /\ ld2 = [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE] /\ nx2 = nx /\ md2 = md /\ rid2 = rid
         \/ ~(ld.loaded = FALSE /\ man # lm) /\ ld.checked = FALSE /\ st2 = st /\ ep2 = ep /\ man2 = man /\ ld2 = [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid] /\ nx2 = nx /\ md2 = md /\ rid2 = rid
         \/ ~(ld.loaded = FALSE /\ man # lm) /\ ~(ld.checked = FALSE) /\ (ld.valid = FALSE \/ ep < man.writerEpoch) /\ st2 = FENCED /\ ep2 = ep /\ man2 = man /\ ld2 = IvResetLoad /\ nx2 = nx /\ md2 = md /\ rid2 = rid
         \/ ~(ld.loaded = FALSE /\ man # lm) /\ ~(ld.checked = FALSE) /\ ld.valid /\ ep = man.writerEpoch /\ st2 = LOAD_SNAPSHOT /\ ep2 = ep /\ man2 = man /\ ld2 = IvResetLoad /\ nx2 = nx + 1 /\ md2 = md /\ rid2 = man.replayAfterWalId
  BY <1>3, IvTP!SMTT("r10") DEF ValidateEpochBeforeReplay, DoRefresh, NeedsManifestLoad, RefreshManifest, ManifestRefreshed, IvResetLoad, IvInv, TypeOK
<1>5. /\ IvWLocType(st2, ep2, man2, ld2, nx2, md2, rid2)
      /\ IvWInvS(st2, ep2, man2, ld2, nx2, md2, rid2, lm, lw, bmid, wal, snapshot, hist)
      /\ IvLocOK(st, ep, man, ld, nx, st2, ep2, man2, ld2, nx2, lm, bmid)
  <2>1. CASE st = VALIDATE_BEFORE_REPLAY /\ ld.loaded = FALSE /\ man # lm /\ st2 = st /\ ep2 = ep /\ man2 = lm /\ ld2 = [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE] /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_NPosS(nx)
          /\ IvW_FenS(st, ep, lm)
          /\ IvW_NxAS(st, nx, lw)
          /\ IvW_NxBS(st, nx, lw)
          /\ IvW_NotNFS(st)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_ResetS(st, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE])
          /\ IvW_EpEqS(st, ep, lm)
          /\ IvW_CBS(st, lm, lm, bmid)
          /\ IvW_ClaimS(st, lm, nx)
          /\ IvW_HistS(st, lm, ep, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, md, lm, hist)
          /\ IvW_NFS(st, lm, ep, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], lm)
          /\ IvO_NFS(st, lm, ep, lm)
          /\ IvO_ReplayS(st, lm, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(st, lm, ep, nx, md, lm, snapshot)
      BY <2>1, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvW_EpEqS, IvW_CBS, IvW_ClaimS, IvW_HistS, IvW_NFS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(st, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE])
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ManS(lm, lm, lw)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3>5. IvW_ChkS([loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE])
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ChkS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_EpS(st, ep, lm, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>7. IvW_EpValS(st, ep, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE])
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpValS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>8. IvW_FrontS(st, lm, ep, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, lm, lw, wal)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>9. IvO_ManS(st, lm, ep, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>10. IvO_RepS(st, lm, ep, nx, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_RepS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>11. IvO_FrontS(st, lm, ep, nx, lm, lw)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>12. IvO_ValidS(st, lm, ep, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ValidS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>13. IvWInvS(st, ep, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, <3>10, <3>11, <3>12, IvTP!SMTT("r10") DEF IvWInvS
    <3>14. IvWLocType(st, ep, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, md, rid)
      BY <2>1, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes, ManifestType
    <3>15. IvLocOK(st, ep, man, ld, nx, st, ep, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, lm, bmid)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3> QED BY <3>13, <3>14, <3>15, <2>1, IvTP!SMTT("r10")
  <2>2. CASE st = VALIDATE_BEFORE_REPLAY /\ ~(ld.loaded = FALSE /\ man # lm) /\ ld.checked = FALSE /\ st2 = st /\ ep2 = ep /\ man2 = man /\ ld2 = [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid] /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_NPosS(nx)
          /\ IvW_EpS(st, ep, man, lm)
          /\ IvW_EpEqS(st, ep, man)
          /\ IvW_CBS(st, man, lm, bmid)
          /\ IvW_FenS(st, ep, lm)
          /\ IvW_NxAS(st, nx, lw)
          /\ IvW_NxBS(st, nx, lw)
          /\ IvW_ClaimS(st, man, nx)
          /\ IvO_ManS(st, man, ep, lm)
          /\ IvO_RepS(st, man, ep, nx, lm)
          /\ IvO_FrontS(st, man, ep, nx, lm, lw)
          /\ IvO_NFS(st, man, ep, lm)
          /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
          /\ IvW_NotNFS(st)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_ResetS(st, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid])
          /\ IvW_HistS(st, man, ep, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, md, lm, hist)
          /\ IvW_NFS(st, man, ep, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], lm)
      BY <2>2, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvW_HistS, IvW_NFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(st, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid])
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ChkS([loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid])
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ChkS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvW_EpValS(st, ep, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid])
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpValS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_FrontS(st, man, ep, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, lm, lw, wal)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>7. IvO_ValidS(st, man, ep, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], lm)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ValidS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvO_ManS, ManifestType
    <3>8. IvWInvS(st, ep, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, IvTP!SMTT("r10") DEF IvWInvS
    <3>9. IvWLocType(st, ep, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, md, rid)
      BY <2>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes, ManifestType
    <3>10. IvLocOK(st, ep, man, ld, nx, st, ep, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, lm, bmid)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3> QED BY <3>8, <3>9, <3>10, <2>2, IvTP!SMTT("r10")
  <2>3. CASE st = VALIDATE_BEFORE_REPLAY /\ ~(ld.loaded = FALSE /\ man # lm) /\ ~(ld.checked = FALSE) /\ (ld.valid = FALSE \/ ep < man.writerEpoch) /\ st2 = FENCED /\ ep2 = ep /\ man2 = man /\ ld2 = IvResetLoad /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_NPosS(nx)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_EpS(FENCED, ep, man, lm)
          /\ IvW_EpEqS(FENCED, ep, man)
          /\ IvW_EpValS(FENCED, ep, man, IvResetLoad)
          /\ IvW_CBS(FENCED, man, lm, bmid)
          /\ IvW_NxAS(FENCED, nx, lw)
          /\ IvW_NxBS(FENCED, nx, lw)
          /\ IvW_ClaimS(FENCED, man, nx)
          /\ IvW_FrontS(FENCED, man, ep, IvResetLoad, nx, lm, lw, wal)
          /\ IvW_HistS(FENCED, man, ep, IvResetLoad, nx, md, lm, hist)
          /\ IvW_NFS(FENCED, man, ep, IvResetLoad, lm)
          /\ IvO_ManS(FENCED, man, ep, lm)
          /\ IvO_RepS(FENCED, man, ep, nx, lm)
          /\ IvO_FrontS(FENCED, man, ep, nx, lm, lw)
          /\ IvO_ValidS(FENCED, man, ep, IvResetLoad, lm)
          /\ IvO_NFS(FENCED, man, ep, lm)
          /\ IvO_ReplayS(FENCED, man, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(FENCED, man, ep, nx, md, lm, snapshot)
          /\ IvW_NotNFS(FENCED)
      BY <2>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(FENCED, man, IvResetLoad)
      BY <2>3, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ChkS(IvResetLoad)
      BY <2>3, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ChkS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvW_ResetS(FENCED, IvResetLoad)
      BY <2>3, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_FenS(FENCED, ep, lm)
      BY <2>3, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_FenS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_EpS, IvO_ManS, IvO_ValidS, ManifestType
    <3>7. IvWInvS(FENCED, ep, man, IvResetLoad, nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, IvTP!SMTT("r10") DEF IvWInvS
    <3>8. IvWLocType(FENCED, ep, man, IvResetLoad, nx, md, rid)
      BY <2>3, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes, IvResetLoad
    <3>10. IvLoc1(st, man, ep, FENCED, man, ep, lm)
      BY <2>3, <1>2, <1>3, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc1, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_FenS, IvW_EpS, ManifestType
    <3>11. IvLoc2(st, ep, man, ld, nx, FENCED, ep, man, IvResetLoad, nx, lm, bmid)
      BY <2>3, <1>2, <1>3, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc2, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_FenS, IvW_EpS, ManifestType
    <3>12. IvLoc3(st, man, ep, FENCED, man, ep, lm)
      BY <2>3, <1>2, <1>3, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc3, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_FenS, IvW_EpS, ManifestType
    <3>13. IvLoc4(st, ep, man, ld, nx, FENCED, ep, man, IvResetLoad, nx, lm)
      BY <2>3, <1>2, <1>3, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_FenS, IvW_EpS, ManifestType
    <3>9. IvLocOK(st, ep, man, ld, nx, FENCED, ep, man, IvResetLoad, nx, lm, bmid)
      BY <3>10, <3>11, <3>12, <3>13, IvTP!SMTT("r10") DEF IvLocOK
    <3> QED BY <3>7, <3>8, <3>9, <2>3, IvTP!SMTT("r10")
  <2>4. CASE st = VALIDATE_BEFORE_REPLAY /\ ~(ld.loaded = FALSE /\ man # lm) /\ ~(ld.checked = FALSE) /\ ld.valid /\ ep = man.writerEpoch /\ st2 = LOAD_SNAPSHOT /\ ep2 = ep /\ man2 = man /\ ld2 = IvResetLoad /\ nx2 = nx + 1 /\ md2 = md /\ rid2 = man.replayAfterWalId
    <3>1. IvW_ManS(man, lm, lw)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_EpValS(LOAD_SNAPSHOT, ep, man, IvResetLoad)
          /\ IvW_CBS(LOAD_SNAPSHOT, man, lm, bmid)
          /\ IvW_FenS(LOAD_SNAPSHOT, ep, lm)
          /\ IvW_NxAS(LOAD_SNAPSHOT, nx + 1, lw)
          /\ IvW_NxBS(LOAD_SNAPSHOT, nx + 1, lw)
          /\ IvW_ClaimS(LOAD_SNAPSHOT, man, nx + 1)
          /\ IvW_HistS(LOAD_SNAPSHOT, man, ep, IvResetLoad, nx + 1, md, lm, hist)
          /\ IvW_NFS(LOAD_SNAPSHOT, man, ep, IvResetLoad, lm)
          /\ IvO_RepS(LOAD_SNAPSHOT, man, ep, nx + 1, lm)
          /\ IvO_ValidS(LOAD_SNAPSHOT, man, ep, IvResetLoad, lm)
          /\ IvO_NFS(LOAD_SNAPSHOT, man, ep, lm)
          /\ IvO_ReplayS(LOAD_SNAPSHOT, man, ep, nx + 1, md, man.replayAfterWalId, lm, hist)
          /\ IvO_CommitS(LOAD_SNAPSHOT, man, ep, nx + 1, md, lm, snapshot)
          /\ IvW_NotNFS(LOAD_SNAPSHOT)
      BY <2>4, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_HistS, IvW_NFS, IvO_RepS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(LOAD_SNAPSHOT, man, IvResetLoad)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ChkS(IvResetLoad)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ChkS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvW_ResetS(LOAD_SNAPSHOT, IvResetLoad)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_NPosS(nx + 1)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NPosS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>7. IvW_EpS(LOAD_SNAPSHOT, ep, man, lm)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>8. IvW_EpEqS(LOAD_SNAPSHOT, ep, man)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpEqS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>9. IvW_FrontS(LOAD_SNAPSHOT, man, ep, IvResetLoad, nx + 1, lm, lw, wal)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>10. IvO_ManS(LOAD_SNAPSHOT, man, ep, lm)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>11. IvO_FrontS(LOAD_SNAPSHOT, man, ep, nx + 1, lm, lw)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>12. IvWInvS(LOAD_SNAPSHOT, ep, man, IvResetLoad, nx + 1, md, man.replayAfterWalId, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, <3>10, <3>11, IvTP!SMTT("r10") DEF IvWInvS
    <3>13. IvWLocType(LOAD_SNAPSHOT, ep, man, IvResetLoad, nx + 1, md, man.replayAfterWalId)
      BY <2>4, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes, IvResetLoad, ManifestType
    <3>14. IvLocOK(st, ep, man, ld, nx, LOAD_SNAPSHOT, ep, man, IvResetLoad, nx + 1, lm, bmid)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3> QED BY <3>12, <3>13, <3>14, <2>4, IvTP!SMTT("r10")
  <2> QED BY <1>4, <2>1, <2>2, <2>3, <2>4, IvTP!SMTT("r10")
<1> QED BY <1>9, <1>5, IvLocalStep2, IvTP!SMTT("r10")

LEMMA IvStepValAfter ==
  ASSUME IvInv, NEW w \in Writers, ValidateEpochAfterReplay(w)
  PROVE IvInv'
<1> DEFINE st == wState[w]  ep == wEpoch[w]  man == wManifest[w]  ld == wManifestLoad[w]
           nx == wNextWalId[w]  md == wMachineData[w]  rid == wReplayId[w]
           st2 == wState'[w]  ep2 == wEpoch'[w]  man2 == wManifest'[w]  ld2 == wManifestLoad'[w]
           nx2 == wNextWalId'[w]  md2 == wMachineData'[w]  rid2 == wReplayId'[w]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
           hist == auxWrittenEntries
<1>2. /\ IvW_NilS(st, man, ld)
      /\ IvW_ManS(man, lm, lw)
      /\ IvW_ChkS(ld)
      /\ IvW_ResetS(st, ld)
      /\ IvW_NPosS(nx)
      /\ IvW_EpS(st, ep, man, lm)
      /\ IvW_EpEqS(st, ep, man)
      /\ IvW_EpValS(st, ep, man, ld)
      /\ IvW_CBS(st, man, lm, bmid)
      /\ IvW_FenS(st, ep, lm)
      /\ IvW_NxAS(st, nx, lw)
      /\ IvW_NxBS(st, nx, lw)
      /\ IvW_ClaimS(st, man, nx)
      /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wal)
      /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist)
      /\ IvW_NFS(st, man, ep, ld, lm)
      /\ IvO_ManS(st, man, ep, lm)
      /\ IvO_RepS(st, man, ep, nx, lm)
      /\ IvO_FrontS(st, man, ep, nx, lm, lw)
      /\ IvO_ValidS(st, man, ep, ld, lm)
      /\ IvO_NFS(st, man, ep, lm)
      /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
      /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
      /\ IvW_NotNFS(st)
  BY IvWOld, IvTP!SMTT("r10") DEF IvWInvS
<1>3. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin WALObjectType /\ NIL \notin Seq(Values)
      /\ bmid \in Nat /\ bmid < lm.id /\ lm.replayAfterWalId >= 1 /\ lm.replayAfterWalId <= lw + 1 /\ lw \in Nat
      /\ ld \in [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]
      /\ man \in ManifestType \cup {NIL} /\ ep \in Nat /\ nx \in Nat /\ md \in Seq(Values) /\ rid \in Nat
      /\ hist \in Seq(HistoryEntryType)
      /\ man \in ManifestType /\ man # NIL
      /\ ep <= man.writerEpoch
  BY SentinelDomain, IvFacts, IvWType, IvCodesLem, <1>2, IvTP!SMTT("r10") DEF BoundaryType, IvCodes, ValidateEpochAfterReplay, IvW_EpS, IvActive
<1>9. /\ UNCHANGED <<manifest, boundary, wal, snapshot, gcType, gcState, gcLastWalId,
                     gcBoundary, gcManifest, auxUsedValues, auxWrittenEntries>>
      /\ wState' = [wState EXCEPT ![w] = wState'[w]]
      /\ wEpoch' = [wEpoch EXCEPT ![w] = wEpoch'[w]]
      /\ wManifest' = [wManifest EXCEPT ![w] = wManifest'[w]]
      /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] = wManifestLoad'[w]]
      /\ wNextWalId' = [wNextWalId EXCEPT ![w] = wNextWalId'[w]]
      /\ wMachineData' = [wMachineData EXCEPT ![w] = wMachineData'[w]]
      /\ wReplayId' = [wReplayId EXCEPT ![w] = wReplayId'[w]]
  BY <1>3, IvTP!SMTT("r10") DEF ValidateEpochAfterReplay, DoRefresh, NeedsManifestLoad, RefreshManifest, ManifestRefreshed, IvResetLoad, IvInv, TypeOK, storeVars, gcVars, auxVars
<1>4. /\ st = VALIDATE_AFTER_REPLAY
      /\ \/ ld.loaded = FALSE /\ man # lm /\ st2 = st /\ ep2 = ep /\ man2 = lm /\ ld2 = [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE] /\ nx2 = nx /\ md2 = md /\ rid2 = rid
         \/ ~(ld.loaded = FALSE /\ man # lm) /\ ld.checked = FALSE /\ st2 = st /\ ep2 = ep /\ man2 = man /\ ld2 = [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid] /\ nx2 = nx /\ md2 = md /\ rid2 = rid
         \/ ~(ld.loaded = FALSE /\ man # lm) /\ ~(ld.checked = FALSE) /\ (ld.valid = FALSE \/ ep < man.writerEpoch) /\ st2 = FENCED /\ ep2 = ep /\ man2 = man /\ ld2 = IvResetLoad /\ nx2 = nx /\ md2 = md /\ rid2 = rid
         \/ ~(ld.loaded = FALSE /\ man # lm) /\ ~(ld.checked = FALSE) /\ ld.valid /\ ep = man.writerEpoch /\ st2 = READY /\ ep2 = ep /\ man2 = man /\ ld2 = IvResetLoad /\ nx2 = nx /\ md2 = md /\ rid2 = rid
  BY <1>3, IvTP!SMTT("r10") DEF ValidateEpochAfterReplay, DoRefresh, NeedsManifestLoad, RefreshManifest, ManifestRefreshed, IvResetLoad, IvInv, TypeOK
<1>5. /\ IvWLocType(st2, ep2, man2, ld2, nx2, md2, rid2)
      /\ IvWInvS(st2, ep2, man2, ld2, nx2, md2, rid2, lm, lw, bmid, wal, snapshot, hist)
      /\ IvLocOK(st, ep, man, ld, nx, st2, ep2, man2, ld2, nx2, lm, bmid)
  <2>1. CASE st = VALIDATE_AFTER_REPLAY /\ ld.loaded = FALSE /\ man # lm /\ st2 = st /\ ep2 = ep /\ man2 = lm /\ ld2 = [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE] /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_NPosS(nx)
          /\ IvW_FenS(st, ep, lm)
          /\ IvW_NxAS(st, nx, lw)
          /\ IvW_NxBS(st, nx, lw)
          /\ IvW_NotNFS(st)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_ResetS(st, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE])
          /\ IvW_EpEqS(st, ep, lm)
          /\ IvW_CBS(st, lm, lm, bmid)
          /\ IvW_ClaimS(st, lm, nx)
          /\ IvW_NFS(st, lm, ep, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], lm)
          /\ IvO_RepS(st, lm, ep, nx, lm)
          /\ IvO_NFS(st, lm, ep, lm)
          /\ IvO_ReplayS(st, lm, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(st, lm, ep, nx, md, lm, snapshot)
      BY <2>1, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvW_EpEqS, IvW_CBS, IvW_ClaimS, IvW_NFS, IvO_RepS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(st, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE])
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ManS(lm, lm, lw)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3>5. IvW_ChkS([loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE])
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ChkS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_EpS(st, ep, lm, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>7. IvW_EpValS(st, ep, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE])
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpValS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>8. IvW_FrontS(st, lm, ep, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, lm, lw, wal)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvO_ManS
    <3>9. IvW_HistS(st, lm, ep, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, md, lm, hist)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_HistS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvO_ManS
    <3>10. IvO_ManS(st, lm, ep, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>11. IvO_FrontS(st, lm, ep, nx, lm, lw)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>12. IvO_ValidS(st, lm, ep, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ValidS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>13. IvWInvS(st, ep, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, <3>10, <3>11, <3>12, IvTP!SMTT("r10") DEF IvWInvS
    <3>14. IvWLocType(st, ep, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, md, rid)
      BY <2>1, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes, ManifestType
    <3>15. IvLocOK(st, ep, man, ld, nx, st, ep, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, lm, bmid)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvO_ManS
    <3> QED BY <3>13, <3>14, <3>15, <2>1, IvTP!SMTT("r10")
  <2>2. CASE st = VALIDATE_AFTER_REPLAY /\ ~(ld.loaded = FALSE /\ man # lm) /\ ld.checked = FALSE /\ st2 = st /\ ep2 = ep /\ man2 = man /\ ld2 = [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid] /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_NPosS(nx)
          /\ IvW_EpS(st, ep, man, lm)
          /\ IvW_EpEqS(st, ep, man)
          /\ IvW_CBS(st, man, lm, bmid)
          /\ IvW_FenS(st, ep, lm)
          /\ IvW_NxAS(st, nx, lw)
          /\ IvW_NxBS(st, nx, lw)
          /\ IvW_ClaimS(st, man, nx)
          /\ IvO_ManS(st, man, ep, lm)
          /\ IvO_RepS(st, man, ep, nx, lm)
          /\ IvO_FrontS(st, man, ep, nx, lm, lw)
          /\ IvO_NFS(st, man, ep, lm)
          /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
          /\ IvW_NotNFS(st)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_ResetS(st, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid])
          /\ IvW_NFS(st, man, ep, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], lm)
      BY <2>2, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvW_NFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(st, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid])
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ChkS([loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid])
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ChkS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvW_EpValS(st, ep, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid])
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpValS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_FrontS(st, man, ep, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, lm, lw, wal)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>7. IvW_HistS(st, man, ep, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, md, lm, hist)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_HistS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>8. IvO_ValidS(st, man, ep, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], lm)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ValidS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvO_ManS, ManifestType
    <3>9. IvWInvS(st, ep, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, IvTP!SMTT("r10") DEF IvWInvS
    <3>10. IvWLocType(st, ep, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, md, rid)
      BY <2>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes, ManifestType
    <3>11. IvLocOK(st, ep, man, ld, nx, st, ep, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, lm, bmid)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3> QED BY <3>9, <3>10, <3>11, <2>2, IvTP!SMTT("r10")
  <2>3. CASE st = VALIDATE_AFTER_REPLAY /\ ~(ld.loaded = FALSE /\ man # lm) /\ ~(ld.checked = FALSE) /\ (ld.valid = FALSE \/ ep < man.writerEpoch) /\ st2 = FENCED /\ ep2 = ep /\ man2 = man /\ ld2 = IvResetLoad /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_NPosS(nx)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_EpS(FENCED, ep, man, lm)
          /\ IvW_EpEqS(FENCED, ep, man)
          /\ IvW_EpValS(FENCED, ep, man, IvResetLoad)
          /\ IvW_CBS(FENCED, man, lm, bmid)
          /\ IvW_NxAS(FENCED, nx, lw)
          /\ IvW_NxBS(FENCED, nx, lw)
          /\ IvW_ClaimS(FENCED, man, nx)
          /\ IvW_FrontS(FENCED, man, ep, IvResetLoad, nx, lm, lw, wal)
          /\ IvW_HistS(FENCED, man, ep, IvResetLoad, nx, md, lm, hist)
          /\ IvW_NFS(FENCED, man, ep, IvResetLoad, lm)
          /\ IvO_ManS(FENCED, man, ep, lm)
          /\ IvO_RepS(FENCED, man, ep, nx, lm)
          /\ IvO_FrontS(FENCED, man, ep, nx, lm, lw)
          /\ IvO_ValidS(FENCED, man, ep, IvResetLoad, lm)
          /\ IvO_NFS(FENCED, man, ep, lm)
          /\ IvO_ReplayS(FENCED, man, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(FENCED, man, ep, nx, md, lm, snapshot)
          /\ IvW_NotNFS(FENCED)
      BY <2>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(FENCED, man, IvResetLoad)
      BY <2>3, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ChkS(IvResetLoad)
      BY <2>3, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ChkS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvW_ResetS(FENCED, IvResetLoad)
      BY <2>3, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_FenS(FENCED, ep, lm)
      BY <2>3, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_FenS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_EpS, IvO_ManS, IvO_ValidS, ManifestType
    <3>7. IvWInvS(FENCED, ep, man, IvResetLoad, nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, IvTP!SMTT("r10") DEF IvWInvS
    <3>8. IvWLocType(FENCED, ep, man, IvResetLoad, nx, md, rid)
      BY <2>3, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes, IvResetLoad
    <3>10. IvLoc1(st, man, ep, FENCED, man, ep, lm)
      BY <2>3, <1>2, <1>3, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc1, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_FenS, IvW_EpS, ManifestType
    <3>11. IvLoc2(st, ep, man, ld, nx, FENCED, ep, man, IvResetLoad, nx, lm, bmid)
      BY <2>3, <1>2, <1>3, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc2, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_FenS, IvW_EpS, ManifestType
    <3>12. IvLoc3(st, man, ep, FENCED, man, ep, lm)
      BY <2>3, <1>2, <1>3, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc3, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_FenS, IvW_EpS, ManifestType
    <3>13. IvLoc4(st, ep, man, ld, nx, FENCED, ep, man, IvResetLoad, nx, lm)
      BY <2>3, <1>2, <1>3, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_FenS, IvW_EpS, ManifestType
    <3>9. IvLocOK(st, ep, man, ld, nx, FENCED, ep, man, IvResetLoad, nx, lm, bmid)
      BY <3>10, <3>11, <3>12, <3>13, IvTP!SMTT("r10") DEF IvLocOK
    <3> QED BY <3>7, <3>8, <3>9, <2>3, IvTP!SMTT("r10")
  <2>4. CASE st = VALIDATE_AFTER_REPLAY /\ ~(ld.loaded = FALSE /\ man # lm) /\ ~(ld.checked = FALSE) /\ ld.valid /\ ep = man.writerEpoch /\ st2 = READY /\ ep2 = ep /\ man2 = man /\ ld2 = IvResetLoad /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_NPosS(nx)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_EpValS(READY, ep, man, IvResetLoad)
          /\ IvW_CBS(READY, man, lm, bmid)
          /\ IvW_FenS(READY, ep, lm)
          /\ IvW_NxAS(READY, nx, lw)
          /\ IvW_NxBS(READY, nx, lw)
          /\ IvW_ClaimS(READY, man, nx)
          /\ IvW_NFS(READY, man, ep, IvResetLoad, lm)
          /\ IvO_RepS(READY, man, ep, nx, lm)
          /\ IvO_ValidS(READY, man, ep, IvResetLoad, lm)
          /\ IvO_NFS(READY, man, ep, lm)
          /\ IvO_ReplayS(READY, man, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(READY, man, ep, nx, md, lm, snapshot)
          /\ IvW_NotNFS(READY)
      BY <2>4, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_NFS, IvO_RepS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(READY, man, IvResetLoad)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ChkS(IvResetLoad)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ChkS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvW_ResetS(READY, IvResetLoad)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_EpS(READY, ep, man, lm)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>7. IvW_EpEqS(READY, ep, man)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpEqS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>8. IvW_FrontS(READY, man, ep, IvResetLoad, nx, lm, lw, wal)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>9. IvW_HistS(READY, man, ep, IvResetLoad, nx, md, lm, hist)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_HistS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>10. IvO_ManS(READY, man, ep, lm)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>11. IvO_FrontS(READY, man, ep, nx, lm, lw)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>12. IvWInvS(READY, ep, man, IvResetLoad, nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, <3>10, <3>11, IvTP!SMTT("r10") DEF IvWInvS
    <3>13. IvWLocType(READY, ep, man, IvResetLoad, nx, md, rid)
      BY <2>4, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes, IvResetLoad
    <3>14. IvLocOK(st, ep, man, ld, nx, READY, ep, man, IvResetLoad, nx, lm, bmid)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3> QED BY <3>12, <3>13, <3>14, <2>4, IvTP!SMTT("r10")
  <2> QED BY <1>4, <2>1, <2>2, <2>3, <2>4, IvTP!SMTT("r10")
<1> QED BY <1>9, <1>5, IvLocalStep2, IvTP!SMTT("r10")

LEMMA IvStepValNotFound ==
  ASSUME IvInv, NEW w \in Writers, ValidateBeforeNotFound(w)
  PROVE IvInv'
<1> DEFINE st == wState[w]  ep == wEpoch[w]  man == wManifest[w]  ld == wManifestLoad[w]
           nx == wNextWalId[w]  md == wMachineData[w]  rid == wReplayId[w]
           st2 == wState'[w]  ep2 == wEpoch'[w]  man2 == wManifest'[w]  ld2 == wManifestLoad'[w]
           nx2 == wNextWalId'[w]  md2 == wMachineData'[w]  rid2 == wReplayId'[w]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
           hist == auxWrittenEntries
<1>2. /\ IvW_NilS(st, man, ld)
      /\ IvW_ManS(man, lm, lw)
      /\ IvW_ChkS(ld)
      /\ IvW_ResetS(st, ld)
      /\ IvW_NPosS(nx)
      /\ IvW_EpS(st, ep, man, lm)
      /\ IvW_EpEqS(st, ep, man)
      /\ IvW_EpValS(st, ep, man, ld)
      /\ IvW_CBS(st, man, lm, bmid)
      /\ IvW_FenS(st, ep, lm)
      /\ IvW_NxAS(st, nx, lw)
      /\ IvW_NxBS(st, nx, lw)
      /\ IvW_ClaimS(st, man, nx)
      /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wal)
      /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist)
      /\ IvW_NFS(st, man, ep, ld, lm)
      /\ IvO_ManS(st, man, ep, lm)
      /\ IvO_RepS(st, man, ep, nx, lm)
      /\ IvO_FrontS(st, man, ep, nx, lm, lw)
      /\ IvO_ValidS(st, man, ep, ld, lm)
      /\ IvO_NFS(st, man, ep, lm)
      /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
      /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
      /\ IvW_NotNFS(st)
  BY IvWOld, IvTP!SMTT("r10") DEF IvWInvS
<1>3. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin WALObjectType /\ NIL \notin Seq(Values)
      /\ bmid \in Nat /\ bmid < lm.id /\ lm.replayAfterWalId >= 1 /\ lm.replayAfterWalId <= lw + 1 /\ lw \in Nat
      /\ ld \in [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]
      /\ man \in ManifestType \cup {NIL} /\ ep \in Nat /\ nx \in Nat /\ md \in Seq(Values) /\ rid \in Nat
      /\ hist \in Seq(HistoryEntryType)
      /\ man \in ManifestType /\ man # NIL
      /\ ep <= man.writerEpoch
      /\ ~IvWillPassS(man, ep, ld, lm)
      /\ ~IvOwnS(st, man, ep, lm)
  BY SentinelDomain, IvFacts, IvWType, IvCodesLem, <1>2, IvTP!SMTT("r10") DEF BoundaryType, IvCodes, ValidateBeforeNotFound, IvW_EpS, IvActive, IvW_NFS, IvO_NFS
<1>9. /\ UNCHANGED <<manifest, boundary, wal, snapshot, gcType, gcState, gcLastWalId,
                     gcBoundary, gcManifest, auxUsedValues, auxWrittenEntries>>
      /\ wState' = [wState EXCEPT ![w] = wState'[w]]
      /\ wEpoch' = [wEpoch EXCEPT ![w] = wEpoch'[w]]
      /\ wManifest' = [wManifest EXCEPT ![w] = wManifest'[w]]
      /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] = wManifestLoad'[w]]
      /\ wNextWalId' = [wNextWalId EXCEPT ![w] = wNextWalId'[w]]
      /\ wMachineData' = [wMachineData EXCEPT ![w] = wMachineData'[w]]
      /\ wReplayId' = [wReplayId EXCEPT ![w] = wReplayId'[w]]
  BY <1>3, IvTP!SMTT("r10") DEF ValidateBeforeNotFound, DoRefresh, NeedsManifestLoad, RefreshManifest, ManifestRefreshed, IvResetLoad, IvInv, TypeOK, storeVars, gcVars, auxVars, IvWillPassS
<1>4. /\ st = VALIDATE_BEFORE_NOT_FOUND
      /\ \/ ld.loaded = FALSE /\ man # lm /\ st2 = st /\ ep2 = ep /\ man2 = lm /\ ld2 = [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE] /\ nx2 = nx /\ md2 = md /\ rid2 = rid
         \/ ~(ld.loaded = FALSE /\ man # lm) /\ ld.checked = FALSE /\ st2 = st /\ ep2 = ep /\ man2 = man /\ ld2 = [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid] /\ nx2 = nx /\ md2 = md /\ rid2 = rid
         \/ ~(ld.loaded = FALSE /\ man # lm) /\ ~(ld.checked = FALSE) /\ (ld.valid = FALSE \/ ep < man.writerEpoch) /\ st2 = FENCED /\ ep2 = ep /\ man2 = man /\ ld2 = IvResetLoad /\ nx2 = nx /\ md2 = md /\ rid2 = rid
  BY <1>3, IvTP!SMTT("r10") DEF ValidateBeforeNotFound, DoRefresh, NeedsManifestLoad, RefreshManifest, ManifestRefreshed, IvResetLoad, IvInv, TypeOK, IvWillPassS
<1>5. /\ IvWLocType(st2, ep2, man2, ld2, nx2, md2, rid2)
      /\ IvWInvS(st2, ep2, man2, ld2, nx2, md2, rid2, lm, lw, bmid, wal, snapshot, hist)
      /\ IvLocOK(st, ep, man, ld, nx, st2, ep2, man2, ld2, nx2, lm, bmid)
  <2>1. CASE st = VALIDATE_BEFORE_NOT_FOUND /\ ld.loaded = FALSE /\ man # lm /\ st2 = st /\ ep2 = ep /\ man2 = lm /\ ld2 = [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE] /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_NPosS(nx)
          /\ IvW_FenS(st, ep, lm)
          /\ IvW_NxAS(st, nx, lw)
          /\ IvW_NxBS(st, nx, lw)
          /\ IvW_NotNFS(st)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_ResetS(st, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE])
          /\ IvW_EpEqS(st, ep, lm)
          /\ IvW_CBS(st, lm, lm, bmid)
          /\ IvW_ClaimS(st, lm, nx)
          /\ IvW_FrontS(st, lm, ep, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, lm, lw, wal)
          /\ IvW_HistS(st, lm, ep, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, md, lm, hist)
          /\ IvO_RepS(st, lm, ep, nx, lm)
          /\ IvO_ReplayS(st, lm, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(st, lm, ep, nx, md, lm, snapshot)
      BY <2>1, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvW_EpEqS, IvW_CBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvO_RepS, IvO_ReplayS, IvO_CommitS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(st, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE])
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ManS(lm, lm, lw)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3>5. IvW_ChkS([loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE])
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ChkS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_EpS(st, ep, lm, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>7. IvW_EpValS(st, ep, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE])
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpValS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>8. IvW_NFS(st, lm, ep, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>9. IvO_ManS(st, lm, ep, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>10. IvO_FrontS(st, lm, ep, nx, lm, lw)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>11. IvO_ValidS(st, lm, ep, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ValidS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>12. IvO_NFS(st, lm, ep, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_NFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>13. IvWInvS(st, ep, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, <3>10, <3>11, <3>12, IvTP!SMTT("r10") DEF IvWInvS
    <3>14. IvWLocType(st, ep, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, md, rid)
      BY <2>1, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes, ManifestType
    <3>15. IvLocOK(st, ep, man, ld, nx, st, ep, lm, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], nx, lm, bmid)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3> QED BY <3>13, <3>14, <3>15, <2>1, IvTP!SMTT("r10")
  <2>2. CASE st = VALIDATE_BEFORE_NOT_FOUND /\ ~(ld.loaded = FALSE /\ man # lm) /\ ld.checked = FALSE /\ st2 = st /\ ep2 = ep /\ man2 = man /\ ld2 = [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid] /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_NPosS(nx)
          /\ IvW_EpS(st, ep, man, lm)
          /\ IvW_EpEqS(st, ep, man)
          /\ IvW_CBS(st, man, lm, bmid)
          /\ IvW_FenS(st, ep, lm)
          /\ IvW_NxAS(st, nx, lw)
          /\ IvW_NxBS(st, nx, lw)
          /\ IvW_ClaimS(st, man, nx)
          /\ IvO_ManS(st, man, ep, lm)
          /\ IvO_RepS(st, man, ep, nx, lm)
          /\ IvO_FrontS(st, man, ep, nx, lm, lw)
          /\ IvO_NFS(st, man, ep, lm)
          /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
          /\ IvW_NotNFS(st)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_ResetS(st, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid])
          /\ IvW_FrontS(st, man, ep, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, lm, lw, wal)
          /\ IvW_HistS(st, man, ep, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, md, lm, hist)
      BY <2>2, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvW_FrontS, IvW_HistS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(st, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid])
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ChkS([loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid])
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ChkS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvW_EpValS(st, ep, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid])
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpValS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_NFS(st, man, ep, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], lm)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>7. IvO_ValidS(st, man, ep, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], lm)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ValidS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>8. IvWInvS(st, ep, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, IvTP!SMTT("r10") DEF IvWInvS
    <3>9. IvWLocType(st, ep, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, md, rid)
      BY <2>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes, ManifestType
    <3>10. IvLocOK(st, ep, man, ld, nx, st, ep, man, [loaded |-> TRUE, checked |-> TRUE, valid |-> man.id > bmid], nx, lm, bmid)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3> QED BY <3>8, <3>9, <3>10, <2>2, IvTP!SMTT("r10")
  <2>3. CASE st = VALIDATE_BEFORE_NOT_FOUND /\ ~(ld.loaded = FALSE /\ man # lm) /\ ~(ld.checked = FALSE) /\ (ld.valid = FALSE \/ ep < man.writerEpoch) /\ st2 = FENCED /\ ep2 = ep /\ man2 = man /\ ld2 = IvResetLoad /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_NPosS(nx)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_EpS(FENCED, ep, man, lm)
          /\ IvW_EpEqS(FENCED, ep, man)
          /\ IvW_EpValS(FENCED, ep, man, IvResetLoad)
          /\ IvW_CBS(FENCED, man, lm, bmid)
          /\ IvW_NxAS(FENCED, nx, lw)
          /\ IvW_NxBS(FENCED, nx, lw)
          /\ IvW_ClaimS(FENCED, man, nx)
          /\ IvW_FrontS(FENCED, man, ep, IvResetLoad, nx, lm, lw, wal)
          /\ IvW_HistS(FENCED, man, ep, IvResetLoad, nx, md, lm, hist)
          /\ IvW_NFS(FENCED, man, ep, IvResetLoad, lm)
          /\ IvO_ManS(FENCED, man, ep, lm)
          /\ IvO_RepS(FENCED, man, ep, nx, lm)
          /\ IvO_FrontS(FENCED, man, ep, nx, lm, lw)
          /\ IvO_ValidS(FENCED, man, ep, IvResetLoad, lm)
          /\ IvO_NFS(FENCED, man, ep, lm)
          /\ IvO_ReplayS(FENCED, man, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(FENCED, man, ep, nx, md, lm, snapshot)
          /\ IvW_NotNFS(FENCED)
      BY <2>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(FENCED, man, IvResetLoad)
      BY <2>3, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ChkS(IvResetLoad)
      BY <2>3, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ChkS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvW_ResetS(FENCED, IvResetLoad)
      BY <2>3, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_FenS(FENCED, ep, lm)
      BY <2>3, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_FenS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_EpS, ManifestType
    <3>7. IvWInvS(FENCED, ep, man, IvResetLoad, nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, IvTP!SMTT("r10") DEF IvWInvS
    <3>8. IvWLocType(FENCED, ep, man, IvResetLoad, nx, md, rid)
      BY <2>3, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes, IvResetLoad
    <3>10. IvLoc1(st, man, ep, FENCED, man, ep, lm)
      BY <2>3, <1>2, <1>3, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc1, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>11. IvLoc2(st, ep, man, ld, nx, FENCED, ep, man, IvResetLoad, nx, lm, bmid)
      BY <2>3, <1>2, <1>3, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc2, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>12. IvLoc3(st, man, ep, FENCED, man, ep, lm)
      BY <2>3, <1>2, <1>3, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc3, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>13. IvLoc4(st, ep, man, ld, nx, FENCED, ep, man, IvResetLoad, nx, lm)
      BY <2>3, <1>2, <1>3, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>9. IvLocOK(st, ep, man, ld, nx, FENCED, ep, man, IvResetLoad, nx, lm, bmid)
      BY <3>10, <3>11, <3>12, <3>13, IvTP!SMTT("r10") DEF IvLocOK
    <3> QED BY <3>7, <3>8, <3>9, <2>3, IvTP!SMTT("r10")
  <2> QED BY <1>4, <2>1, <2>2, <2>3, IvTP!SMTT("r10")
<1> QED BY <1>9, <1>5, IvLocalStep2, IvTP!SMTT("r10")

LEMMA IvStepReplayWAL ==
  ASSUME IvInv, NEW w \in Writers, ReplayWAL(w)
  PROVE IvInv'
<1> DEFINE st == wState[w]  ep == wEpoch[w]  man == wManifest[w]  ld == wManifestLoad[w]
           nx == wNextWalId[w]  md == wMachineData[w]  rid == wReplayId[w]
           st2 == wState'[w]  ep2 == wEpoch'[w]  man2 == wManifest'[w]  ld2 == wManifestLoad'[w]
           nx2 == wNextWalId'[w]  md2 == wMachineData'[w]  rid2 == wReplayId'[w]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
           hist == auxWrittenEntries
           rd == ReadWalEntry(rid)
<1>2. /\ IvW_NilS(st, man, ld)
      /\ IvW_ManS(man, lm, lw)
      /\ IvW_ChkS(ld)
      /\ IvW_ResetS(st, ld)
      /\ IvW_NPosS(nx)
      /\ IvW_EpS(st, ep, man, lm)
      /\ IvW_EpEqS(st, ep, man)
      /\ IvW_EpValS(st, ep, man, ld)
      /\ IvW_CBS(st, man, lm, bmid)
      /\ IvW_FenS(st, ep, lm)
      /\ IvW_NxAS(st, nx, lw)
      /\ IvW_NxBS(st, nx, lw)
      /\ IvW_ClaimS(st, man, nx)
      /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wal)
      /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist)
      /\ IvW_NFS(st, man, ep, ld, lm)
      /\ IvO_ManS(st, man, ep, lm)
      /\ IvO_RepS(st, man, ep, nx, lm)
      /\ IvO_FrontS(st, man, ep, nx, lm, lw)
      /\ IvO_ValidS(st, man, ep, ld, lm)
      /\ IvO_NFS(st, man, ep, lm)
      /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
      /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
      /\ IvW_NotNFS(st)
  BY IvWOld, IvTP!SMTT("r10") DEF IvWInvS
<1>3. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin WALObjectType /\ NIL \notin Seq(Values)
      /\ bmid \in Nat /\ bmid < lm.id /\ lm.replayAfterWalId >= 1 /\ lm.replayAfterWalId <= lw + 1 /\ lw \in Nat
      /\ ld \in [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]
      /\ man \in ManifestType \cup {NIL} /\ ep \in Nat /\ nx \in Nat /\ md \in Seq(Values) /\ rid \in Nat
      /\ hist \in Seq(HistoryEntryType)
      /\ man \in ManifestType /\ man # NIL
      /\ \A i \in DOMAIN wal : wal[i] \in WALObjectType
      /\ \A i \in lm.replayAfterWalId..lw : i \in DOMAIN wal
      /\ \A i \in DOMAIN wal : i <= lw
      /\ IvL_DH /\ IvL_WH /\ IvL_HInc
      /\ ld = IvResetLoad /\ man.writerEpoch = ep
  BY SentinelDomain, IvFacts, IvWType, IvCodesLem, <1>2, IvTP!SMTT("r10") DEF BoundaryType, IvCodes, ReplayWAL, IvInv, IvWalInv, TypeOK, IvW_ResetS, IvW_EpEqS, IvValidate, IvActive
<1>9. /\ UNCHANGED <<manifest, boundary, wal, snapshot, gcType, gcState, gcLastWalId,
                     gcBoundary, gcManifest, auxUsedValues, auxWrittenEntries>>
      /\ wState' = [wState EXCEPT ![w] = wState'[w]]
      /\ wEpoch' = [wEpoch EXCEPT ![w] = wEpoch'[w]]
      /\ wManifest' = [wManifest EXCEPT ![w] = wManifest'[w]]
      /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] = wManifestLoad'[w]]
      /\ wNextWalId' = [wNextWalId EXCEPT ![w] = wNextWalId'[w]]
      /\ wMachineData' = [wMachineData EXCEPT ![w] = wMachineData'[w]]
      /\ wReplayId' = [wReplayId EXCEPT ![w] = wReplayId'[w]]
  BY <1>3, IvTP!SMTT("r10") DEF ReplayWAL, ReadWalEntry, IvInv, TypeOK, storeVars, gcVars, auxVars, ReadWalEntry, WALObjectType, DataObjectType, FenceObjectType
<1>4. /\ st = REPLAY_WAL
      /\ \/ rid = nx /\ st2 = VALIDATE_AFTER_REPLAY /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = 0
         \/ rid # nx /\ rd = NIL /\ st2 = VALIDATE_BEFORE_NOT_FOUND /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
         \/ rid # nx /\ rd # NIL /\ rd.kind = DATA /\ st2 = st /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = Append(md, rd.value) /\ rid2 = rid + 1
         \/ rid # nx /\ rd # NIL /\ rd.kind = FENCE /\ st2 = st /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid + 1
  BY <1>3, IvTP!SMTT("r10") DEF ReplayWAL, ReadWalEntry, IvInv, TypeOK, ReadWalEntry, WALObjectType, DataObjectType, FenceObjectType
<1>5. /\ IvWLocType(st2, ep2, man2, ld2, nx2, md2, rid2)
      /\ IvWInvS(st2, ep2, man2, ld2, nx2, md2, rid2, lm, lw, bmid, wal, snapshot, hist)
      /\ IvLocOK(st, ep, man, ld, nx, st2, ep2, man2, ld2, nx2, lm, bmid)
  <2>1. CASE st = REPLAY_WAL /\ rid = nx /\ st2 = VALIDATE_AFTER_REPLAY /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = 0
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_ChkS(ld)
          /\ IvW_NPosS(nx)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_ResetS(VALIDATE_AFTER_REPLAY, ld)
          /\ IvW_EpEqS(VALIDATE_AFTER_REPLAY, ep, man)
          /\ IvW_CBS(VALIDATE_AFTER_REPLAY, man, lm, bmid)
          /\ IvW_FenS(VALIDATE_AFTER_REPLAY, ep, lm)
          /\ IvW_NxAS(VALIDATE_AFTER_REPLAY, nx, lw)
          /\ IvW_NxBS(VALIDATE_AFTER_REPLAY, nx, lw)
          /\ IvW_ClaimS(VALIDATE_AFTER_REPLAY, man, nx)
          /\ IvW_NFS(VALIDATE_AFTER_REPLAY, man, ep, ld, lm)
          /\ IvO_RepS(VALIDATE_AFTER_REPLAY, man, ep, nx, lm)
          /\ IvO_NFS(VALIDATE_AFTER_REPLAY, man, ep, lm)
          /\ IvO_ReplayS(VALIDATE_AFTER_REPLAY, man, ep, nx, md, 0, lm, hist)
          /\ IvO_CommitS(VALIDATE_AFTER_REPLAY, man, ep, nx, md, lm, snapshot)
          /\ IvW_NotNFS(VALIDATE_AFTER_REPLAY)
      BY <2>1, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvW_EpEqS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_NFS, IvO_RepS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(VALIDATE_AFTER_REPLAY, man, ld)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_EpS(VALIDATE_AFTER_REPLAY, ep, man, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvW_EpValS(VALIDATE_AFTER_REPLAY, ep, man, ld)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpValS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_FrontS(VALIDATE_AFTER_REPLAY, man, ep, ld, nx, lm, lw, wal)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>7. IvW_HistS(VALIDATE_AFTER_REPLAY, man, ep, ld, nx, md, lm, hist)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_HistS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvO_ReplayS
    <3>8. IvO_ManS(VALIDATE_AFTER_REPLAY, man, ep, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>9. IvO_FrontS(VALIDATE_AFTER_REPLAY, man, ep, nx, lm, lw)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>10. IvO_ValidS(VALIDATE_AFTER_REPLAY, man, ep, ld, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ValidS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>11. IvWInvS(VALIDATE_AFTER_REPLAY, ep, man, ld, nx, md, 0, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, <3>10, IvTP!SMTT("r10") DEF IvWInvS
    <3>12. IvWLocType(VALIDATE_AFTER_REPLAY, ep, man, ld, nx, md, 0)
      BY <2>1, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes
    <3>13. IvLocOK(st, ep, man, ld, nx, VALIDATE_AFTER_REPLAY, ep, man, ld, nx, lm, bmid)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3> QED BY <3>11, <3>12, <3>13, <2>1, IvTP!SMTT("r10")
  <2>2. CASE st = REPLAY_WAL /\ rid # nx /\ rd = NIL /\ st2 = VALIDATE_BEFORE_NOT_FOUND /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_ChkS(ld)
          /\ IvW_NPosS(nx)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_ResetS(VALIDATE_BEFORE_NOT_FOUND, ld)
          /\ IvW_EpEqS(VALIDATE_BEFORE_NOT_FOUND, ep, man)
          /\ IvW_CBS(VALIDATE_BEFORE_NOT_FOUND, man, lm, bmid)
          /\ IvW_FenS(VALIDATE_BEFORE_NOT_FOUND, ep, lm)
          /\ IvW_NxAS(VALIDATE_BEFORE_NOT_FOUND, nx, lw)
          /\ IvW_NxBS(VALIDATE_BEFORE_NOT_FOUND, nx, lw)
          /\ IvW_ClaimS(VALIDATE_BEFORE_NOT_FOUND, man, nx)
          /\ IvW_FrontS(VALIDATE_BEFORE_NOT_FOUND, man, ep, ld, nx, lm, lw, wal)
          /\ IvW_HistS(VALIDATE_BEFORE_NOT_FOUND, man, ep, ld, nx, md, lm, hist)
          /\ IvO_RepS(VALIDATE_BEFORE_NOT_FOUND, man, ep, nx, lm)
          /\ IvO_ReplayS(VALIDATE_BEFORE_NOT_FOUND, man, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(VALIDATE_BEFORE_NOT_FOUND, man, ep, nx, md, lm, snapshot)
          /\ IvW_NotNFS(VALIDATE_BEFORE_NOT_FOUND)
      BY <2>2, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvW_EpEqS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvO_RepS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(VALIDATE_BEFORE_NOT_FOUND, man, ld)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_EpS(VALIDATE_BEFORE_NOT_FOUND, ep, man, lm)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvW_EpValS(VALIDATE_BEFORE_NOT_FOUND, ep, man, ld)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpValS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_NFS(VALIDATE_BEFORE_NOT_FOUND, man, ep, ld, lm)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvO_ReplayS, IvO_FrontS, ReadWalEntry, ManifestType
    <3>7. IvO_ManS(VALIDATE_BEFORE_NOT_FOUND, man, ep, lm)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>8. IvO_FrontS(VALIDATE_BEFORE_NOT_FOUND, man, ep, nx, lm, lw)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>9. IvO_ValidS(VALIDATE_BEFORE_NOT_FOUND, man, ep, ld, lm)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ValidS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>10. IvO_NFS(VALIDATE_BEFORE_NOT_FOUND, man, ep, lm)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_NFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvO_ReplayS, IvO_FrontS, ReadWalEntry, ManifestType
    <3>11. IvWInvS(VALIDATE_BEFORE_NOT_FOUND, ep, man, ld, nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, <3>10, IvTP!SMTT("r10") DEF IvWInvS
    <3>12. IvWLocType(VALIDATE_BEFORE_NOT_FOUND, ep, man, ld, nx, md, rid)
      BY <2>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes
    <3>13. IvLocOK(st, ep, man, ld, nx, VALIDATE_BEFORE_NOT_FOUND, ep, man, ld, nx, lm, bmid)
      BY <2>2, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3> QED BY <3>11, <3>12, <3>13, <2>2, IvTP!SMTT("r10")
  <2>3. CASE st = REPLAY_WAL /\ rid # nx /\ rd # NIL /\ rd.kind = DATA /\ st2 = st /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = Append(md, rd.value) /\ rid2 = rid + 1
    <3>1. /\ IvW_NilS(st, man, ld)
          /\ IvW_ManS(man, lm, lw)
          /\ IvW_ChkS(ld)
          /\ IvW_ResetS(st, ld)
          /\ IvW_NPosS(nx)
          /\ IvW_EpS(st, ep, man, lm)
          /\ IvW_EpEqS(st, ep, man)
          /\ IvW_EpValS(st, ep, man, ld)
          /\ IvW_CBS(st, man, lm, bmid)
          /\ IvW_FenS(st, ep, lm)
          /\ IvW_NxAS(st, nx, lw)
          /\ IvW_NxBS(st, nx, lw)
          /\ IvW_ClaimS(st, man, nx)
          /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wal)
          /\ IvW_NFS(st, man, ep, ld, lm)
          /\ IvO_ManS(st, man, ep, lm)
          /\ IvO_RepS(st, man, ep, nx, lm)
          /\ IvO_FrontS(st, man, ep, nx, lm, lw)
          /\ IvO_ValidS(st, man, ep, ld, lm)
          /\ IvO_NFS(st, man, ep, lm)
          /\ IvW_NotNFS(st)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_HistS(st, man, ep, ld, nx, Append(md, rd.value), lm, hist)
          /\ IvO_CommitS(st, man, ep, nx, Append(md, rd.value), lm, snapshot)
      BY <2>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_HistS, IvO_CommitS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvO_ReplayS(st, man, ep, nx, Append(md, rd.value), rid + 1, lm, hist)
      <4>1. SUFFICES ASSUME IvOwnS(REPLAY_WAL, man, ep, lm)
                    PROVE /\ lm.replayAfterWalId <= rid + 1 /\ rid + 1 <= nx
                          /\ IvHPh(Append(md, rd.value), rid + 1, hist)
        BY IvTP!SMTT("r10") DEF IvO_ReplayS
      <4>2. lm.replayAfterWalId <= rid /\ rid <= nx /\ IvHPh(md, rid, hist)
        BY <4>1, <2>3, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ReplayS, IvOwnS, IvActive, IvCodes
      <4>3. rid \in DOMAIN wal /\ rd = wal[rid] /\ rd.kind = DATA
        BY <2>3, IvTP!SMTT("r10") DEF ReadWalEntry
      <4>4. \E i \in 1..Len(hist) : hist[i].walId = rid /\ hist[i].value = rd.value
        BY <4>3, <1>3, IvTP!SMTT("r10") DEF IvL_DH
      <4>5. IvHPh(Append(md, rd.value), rid + 1, hist)
        BY <4>2, <4>4, <1>3, IvHPhData, IvTP!SMTT("r10") DEF IvL_HInc
      <4> QED BY <4>2, <4>5, <2>3, <1>3, IvTP!SMTT("r10") DEF ManifestType
    <3>4. IvWInvS(st, ep, man, ld, nx, Append(md, rd.value), rid + 1, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, IvTP!SMTT("r10") DEF IvWInvS
    <3>5. IvWLocType(st, ep, man, ld, nx, Append(md, rd.value), rid + 1)
      BY <2>3, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes, ReadWalEntry, WALObjectType, DataObjectType, FenceObjectType
    <3>6. IvLocOK(st, ep, man, ld, nx, st, ep, man, ld, nx, lm, bmid)
      BY <2>3, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3> QED BY <3>4, <3>5, <3>6, <2>3, IvTP!SMTT("r10")
  <2>4. CASE st = REPLAY_WAL /\ rid # nx /\ rd # NIL /\ rd.kind = FENCE /\ st2 = st /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid + 1
    <3>1. /\ IvW_NilS(st, man, ld)
          /\ IvW_ManS(man, lm, lw)
          /\ IvW_ChkS(ld)
          /\ IvW_ResetS(st, ld)
          /\ IvW_NPosS(nx)
          /\ IvW_EpS(st, ep, man, lm)
          /\ IvW_EpEqS(st, ep, man)
          /\ IvW_EpValS(st, ep, man, ld)
          /\ IvW_CBS(st, man, lm, bmid)
          /\ IvW_FenS(st, ep, lm)
          /\ IvW_NxAS(st, nx, lw)
          /\ IvW_NxBS(st, nx, lw)
          /\ IvW_ClaimS(st, man, nx)
          /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wal)
          /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist)
          /\ IvW_NFS(st, man, ep, ld, lm)
          /\ IvO_ManS(st, man, ep, lm)
          /\ IvO_RepS(st, man, ep, nx, lm)
          /\ IvO_FrontS(st, man, ep, nx, lm, lw)
          /\ IvO_ValidS(st, man, ep, ld, lm)
          /\ IvO_NFS(st, man, ep, lm)
          /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
          /\ IvW_NotNFS(st)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. IvO_ReplayS(st, man, ep, nx, md, rid + 1, lm, hist)
      <4>1. SUFFICES ASSUME IvOwnS(REPLAY_WAL, man, ep, lm)
                    PROVE /\ lm.replayAfterWalId <= rid + 1 /\ rid + 1 <= nx
                          /\ IvHPh(md, rid + 1, hist)
        BY IvTP!SMTT("r10") DEF IvO_ReplayS
      <4>2. lm.replayAfterWalId <= rid /\ rid <= nx /\ IvHPh(md, rid, hist)
        BY <4>1, <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ReplayS, IvOwnS, IvActive, IvCodes
      <4>3. rid \in DOMAIN wal /\ wal[rid].kind = FENCE
        BY <2>4, IvTP!SMTT("r10") DEF ReadWalEntry
      <4>4. \A i \in 1..Len(hist) : hist[i].walId # rid
        BY <4>2, <4>3, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvL_WH, IvCodes, ManifestType
      <4>5. IvHPh(md, rid + 1, hist)
        BY <4>2, <4>4, <1>3, IvHPhFence, IvTP!SMTT("r10")
      <4> QED BY <4>2, <4>5, <2>4, <1>3, IvTP!SMTT("r10") DEF ManifestType
    <3>3. IvWInvS(st, ep, man, ld, nx, md, rid + 1, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, IvTP!SMTT("r10") DEF IvWInvS
    <3>4. IvWLocType(st, ep, man, ld, nx, md, rid + 1)
      BY <2>4, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes
    <3>5. IvLocOK(st, ep, man, ld, nx, st, ep, man, ld, nx, lm, bmid)
      BY <2>4, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3> QED BY <3>3, <3>4, <3>5, <2>4, IvTP!SMTT("r10")
  <2> QED BY <1>4, <2>1, <2>2, <2>3, <2>4, IvTP!SMTT("r10")
<1> QED BY <1>9, <1>5, IvLocalStep2, IvTP!SMTT("r10")

LEMMA IvStepWriteFenceA ==
  ASSUME IvInv, NEW w \in Writers, WriteFenceWalEntry(w), wNextWalId[w] \in DOMAIN wal
  PROVE IvInv'
<1> DEFINE st == wState[w]  ep == wEpoch[w]  man == wManifest[w]  ld == wManifestLoad[w]
           nx == wNextWalId[w]  md == wMachineData[w]  rid == wReplayId[w]
           st2 == wState'[w]  ep2 == wEpoch'[w]  man2 == wManifest'[w]  ld2 == wManifestLoad'[w]
           nx2 == wNextWalId'[w]  md2 == wMachineData'[w]  rid2 == wReplayId'[w]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
           hist == auxWrittenEntries
<1>0. IvWriteFenceX(w)
  BY IvWriteFenceXL
<1>2. /\ IvW_NilS(st, man, ld)
      /\ IvW_ManS(man, lm, lw)
      /\ IvW_ChkS(ld)
      /\ IvW_ResetS(st, ld)
      /\ IvW_NPosS(nx)
      /\ IvW_EpS(st, ep, man, lm)
      /\ IvW_EpEqS(st, ep, man)
      /\ IvW_EpValS(st, ep, man, ld)
      /\ IvW_CBS(st, man, lm, bmid)
      /\ IvW_FenS(st, ep, lm)
      /\ IvW_NxAS(st, nx, lw)
      /\ IvW_NxBS(st, nx, lw)
      /\ IvW_ClaimS(st, man, nx)
      /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wal)
      /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist)
      /\ IvW_NFS(st, man, ep, ld, lm)
      /\ IvO_ManS(st, man, ep, lm)
      /\ IvO_RepS(st, man, ep, nx, lm)
      /\ IvO_FrontS(st, man, ep, nx, lm, lw)
      /\ IvO_ValidS(st, man, ep, ld, lm)
      /\ IvO_NFS(st, man, ep, lm)
      /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
      /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
      /\ IvW_NotNFS(st)
  BY IvWOld, IvTP!SMTT("r10") DEF IvWInvS
<1>3. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin WALObjectType /\ NIL \notin Seq(Values)
      /\ bmid \in Nat /\ bmid < lm.id /\ lm.replayAfterWalId >= 1 /\ lm.replayAfterWalId <= lw + 1 /\ lw \in Nat
      /\ ld \in [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]
      /\ man \in ManifestType \cup {NIL} /\ ep \in Nat /\ nx \in Nat /\ md \in Seq(Values) /\ rid \in Nat
      /\ hist \in Seq(HistoryEntryType)
      /\ man \in ManifestType /\ man # NIL
      /\ nx \in DOMAIN wal
      /\ \A i \in DOMAIN wal : i <= lw
      /\ ld = IvResetLoad /\ man.writerEpoch = ep
  BY SentinelDomain, IvFacts, IvWType, IvCodesLem, <1>0, <1>2, IvTP!SMTT("r10") DEF BoundaryType, IvCodes, IvWriteFenceX, IvW_ResetS, IvW_EpEqS, IvValidate, IvActive
<1>9. /\ UNCHANGED <<manifest, boundary, wal, snapshot, gcType, gcState, gcLastWalId,
                     gcBoundary, gcManifest, auxUsedValues, auxWrittenEntries>>
      /\ wState' = [wState EXCEPT ![w] = wState'[w]]
      /\ wEpoch' = [wEpoch EXCEPT ![w] = wEpoch'[w]]
      /\ wManifest' = [wManifest EXCEPT ![w] = wManifest'[w]]
      /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] = wManifestLoad'[w]]
      /\ wNextWalId' = [wNextWalId EXCEPT ![w] = wNextWalId'[w]]
      /\ wMachineData' = [wMachineData EXCEPT ![w] = wMachineData'[w]]
      /\ wReplayId' = [wReplayId EXCEPT ![w] = wReplayId'[w]]
  BY <1>3, <1>0, IvTP!SMTT("r10") DEF IvWriteFenceX, IvExtF, IvInv, TypeOK, storeVars, gcVars, auxVars
<1>4. /\ st = WRITE_FENCE
      /\ \/ st2 = VALIDATE_BEFORE_RETRY /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
  BY <1>3, <1>0, IvTP!SMTT("r10") DEF IvWriteFenceX, IvExtF, IvInv, TypeOK
<1>5. /\ IvWLocType(st2, ep2, man2, ld2, nx2, md2, rid2)
      /\ IvWInvS(st2, ep2, man2, ld2, nx2, md2, rid2, lm, lw, bmid, wal, snapshot, hist)
      /\ IvLocOK(st, ep, man, ld, nx, st2, ep2, man2, ld2, nx2, lm, bmid)
  <2>1. CASE st = WRITE_FENCE /\ st2 = VALIDATE_BEFORE_RETRY /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_ChkS(ld)
          /\ IvW_NPosS(nx)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_ResetS(VALIDATE_BEFORE_RETRY, ld)
          /\ IvW_EpEqS(VALIDATE_BEFORE_RETRY, ep, man)
          /\ IvW_CBS(VALIDATE_BEFORE_RETRY, man, lm, bmid)
          /\ IvW_FenS(VALIDATE_BEFORE_RETRY, ep, lm)
          /\ IvW_NxAS(VALIDATE_BEFORE_RETRY, nx, lw)
          /\ IvW_ClaimS(VALIDATE_BEFORE_RETRY, man, nx)
          /\ IvW_FrontS(VALIDATE_BEFORE_RETRY, man, ep, ld, nx, lm, lw, wal)
          /\ IvW_HistS(VALIDATE_BEFORE_RETRY, man, ep, ld, nx, md, lm, hist)
          /\ IvW_NFS(VALIDATE_BEFORE_RETRY, man, ep, ld, lm)
          /\ IvO_FrontS(VALIDATE_BEFORE_RETRY, man, ep, nx, lm, lw)
          /\ IvO_NFS(VALIDATE_BEFORE_RETRY, man, ep, lm)
          /\ IvO_ReplayS(VALIDATE_BEFORE_RETRY, man, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(VALIDATE_BEFORE_RETRY, man, ep, nx, md, lm, snapshot)
          /\ IvW_NotNFS(VALIDATE_BEFORE_RETRY)
      BY <2>1, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvW_EpEqS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_FrontS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(VALIDATE_BEFORE_RETRY, man, ld)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_EpS(VALIDATE_BEFORE_RETRY, ep, man, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvW_EpValS(VALIDATE_BEFORE_RETRY, ep, man, ld)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpValS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_NxBS(VALIDATE_BEFORE_RETRY, nx, lw)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NxBS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>7. IvO_ManS(VALIDATE_BEFORE_RETRY, man, ep, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>8. IvO_RepS(VALIDATE_BEFORE_RETRY, man, ep, nx, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_RepS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>9. IvO_ValidS(VALIDATE_BEFORE_RETRY, man, ep, ld, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ValidS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>10. IvWInvS(VALIDATE_BEFORE_RETRY, ep, man, ld, nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, IvTP!SMTT("r10") DEF IvWInvS
    <3>11. IvWLocType(VALIDATE_BEFORE_RETRY, ep, man, ld, nx, md, rid)
      BY <2>1, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes
    <3>12. IvLocOK(st, ep, man, ld, nx, VALIDATE_BEFORE_RETRY, ep, man, ld, nx, lm, bmid)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvResetLoad
    <3> QED BY <3>10, <3>11, <3>12, <2>1, IvTP!SMTT("r10")
  <2> QED BY <1>4, <2>1, IvTP!SMTT("r10")
<1> QED BY <1>9, <1>5, IvLocalStep2, IvTP!SMTT("r10")

LEMMA IvStepAppendA ==
  ASSUME IvInv, NEW w \in Writers, NEW v \in Values, AppendEntryToWAL(w, v), wNextWalId[w] \in DOMAIN wal
  PROVE IvInv'
<1> DEFINE st == wState[w]  ep == wEpoch[w]  man == wManifest[w]  ld == wManifestLoad[w]
           nx == wNextWalId[w]  md == wMachineData[w]  rid == wReplayId[w]
           st2 == wState'[w]  ep2 == wEpoch'[w]  man2 == wManifest'[w]  ld2 == wManifestLoad'[w]
           nx2 == wNextWalId'[w]  md2 == wMachineData'[w]  rid2 == wReplayId'[w]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
           hist == auxWrittenEntries
<1>0. IvAppendX(w, v)
  BY IvAppendXL
<1>2. /\ IvW_NilS(st, man, ld)
      /\ IvW_ManS(man, lm, lw)
      /\ IvW_ChkS(ld)
      /\ IvW_ResetS(st, ld)
      /\ IvW_NPosS(nx)
      /\ IvW_EpS(st, ep, man, lm)
      /\ IvW_EpEqS(st, ep, man)
      /\ IvW_EpValS(st, ep, man, ld)
      /\ IvW_CBS(st, man, lm, bmid)
      /\ IvW_FenS(st, ep, lm)
      /\ IvW_NxAS(st, nx, lw)
      /\ IvW_NxBS(st, nx, lw)
      /\ IvW_ClaimS(st, man, nx)
      /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wal)
      /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist)
      /\ IvW_NFS(st, man, ep, ld, lm)
      /\ IvO_ManS(st, man, ep, lm)
      /\ IvO_RepS(st, man, ep, nx, lm)
      /\ IvO_FrontS(st, man, ep, nx, lm, lw)
      /\ IvO_ValidS(st, man, ep, ld, lm)
      /\ IvO_NFS(st, man, ep, lm)
      /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
      /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
      /\ IvW_NotNFS(st)
  BY IvWOld, IvTP!SMTT("r10") DEF IvWInvS
<1>3. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin WALObjectType /\ NIL \notin Seq(Values)
      /\ bmid \in Nat /\ bmid < lm.id /\ lm.replayAfterWalId >= 1 /\ lm.replayAfterWalId <= lw + 1 /\ lw \in Nat
      /\ ld \in [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]
      /\ man \in ManifestType \cup {NIL} /\ ep \in Nat /\ nx \in Nat /\ md \in Seq(Values) /\ rid \in Nat
      /\ hist \in Seq(HistoryEntryType)
      /\ man \in ManifestType /\ man # NIL
      /\ nx \in DOMAIN wal
      /\ \A i \in DOMAIN wal : i <= lw
      /\ ld = IvResetLoad
  BY SentinelDomain, IvFacts, IvWType, IvCodesLem, <1>0, <1>2, IvTP!SMTT("r10") DEF BoundaryType, IvCodes, IvAppendX, IvW_ResetS, IvValidate
<1>9. /\ UNCHANGED <<manifest, boundary, wal, snapshot, gcType, gcState, gcLastWalId,
                     gcBoundary, gcManifest, auxUsedValues, auxWrittenEntries>>
      /\ wState' = [wState EXCEPT ![w] = wState'[w]]
      /\ wEpoch' = [wEpoch EXCEPT ![w] = wEpoch'[w]]
      /\ wManifest' = [wManifest EXCEPT ![w] = wManifest'[w]]
      /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] = wManifestLoad'[w]]
      /\ wNextWalId' = [wNextWalId EXCEPT ![w] = wNextWalId'[w]]
      /\ wMachineData' = [wMachineData EXCEPT ![w] = wMachineData'[w]]
      /\ wReplayId' = [wReplayId EXCEPT ![w] = wReplayId'[w]]
  BY <1>3, <1>0, IvTP!SMTT("r10") DEF IvAppendX, IvExtF, IvInv, TypeOK, storeVars, gcVars, auxVars
<1>4. /\ st = READY
      /\ \/ st2 = FENCED /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
  BY <1>3, <1>0, IvTP!SMTT("r10") DEF IvAppendX, IvExtF, IvInv, TypeOK
<1>5. /\ IvWLocType(st2, ep2, man2, ld2, nx2, md2, rid2)
      /\ IvWInvS(st2, ep2, man2, ld2, nx2, md2, rid2, lm, lw, bmid, wal, snapshot, hist)
      /\ IvLocOK(st, ep, man, ld, nx, st2, ep2, man2, ld2, nx2, lm, bmid)
  <2>1. CASE st = READY /\ st2 = FENCED /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_ChkS(ld)
          /\ IvW_NPosS(nx)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_EpS(FENCED, ep, man, lm)
          /\ IvW_EpEqS(FENCED, ep, man)
          /\ IvW_EpValS(FENCED, ep, man, ld)
          /\ IvW_CBS(FENCED, man, lm, bmid)
          /\ IvW_NxAS(FENCED, nx, lw)
          /\ IvW_NxBS(FENCED, nx, lw)
          /\ IvW_ClaimS(FENCED, man, nx)
          /\ IvW_FrontS(FENCED, man, ep, ld, nx, lm, lw, wal)
          /\ IvW_HistS(FENCED, man, ep, ld, nx, md, lm, hist)
          /\ IvW_NFS(FENCED, man, ep, ld, lm)
          /\ IvO_ManS(FENCED, man, ep, lm)
          /\ IvO_RepS(FENCED, man, ep, nx, lm)
          /\ IvO_FrontS(FENCED, man, ep, nx, lm, lw)
          /\ IvO_ValidS(FENCED, man, ep, ld, lm)
          /\ IvO_NFS(FENCED, man, ep, lm)
          /\ IvO_ReplayS(FENCED, man, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(FENCED, man, ep, nx, md, lm, snapshot)
          /\ IvW_NotNFS(FENCED)
      BY <2>1, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(FENCED, man, ld)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ResetS(FENCED, ld)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvW_FenS(FENCED, ep, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_FenS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_EpS, IvO_FrontS, ManifestType
    <3>6. IvWInvS(FENCED, ep, man, ld, nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, IvTP!SMTT("r10") DEF IvWInvS
    <3>7. IvWLocType(FENCED, ep, man, ld, nx, md, rid)
      BY <2>1, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes
    <3>9. IvLoc1(st, man, ep, FENCED, man, ep, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc1, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvO_FrontS
    <3>10. IvLoc2(st, ep, man, ld, nx, FENCED, ep, man, ld, nx, lm, bmid)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc2, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvO_FrontS
    <3>11. IvLoc3(st, man, ep, FENCED, man, ep, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc3, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvO_FrontS
    <3>12. IvLoc4(st, ep, man, ld, nx, FENCED, ep, man, ld, nx, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvO_FrontS
    <3>8. IvLocOK(st, ep, man, ld, nx, FENCED, ep, man, ld, nx, lm, bmid)
      BY <3>9, <3>10, <3>11, <3>12, IvTP!SMTT("r10") DEF IvLocOK
    <3> QED BY <3>6, <3>7, <3>8, <2>1, IvTP!SMTT("r10")
  <2> QED BY <1>4, <2>1, IvTP!SMTT("r10")
<1> QED BY <1>9, <1>5, IvLocalStep2, IvTP!SMTT("r10")

LEMMA IvStepClaimA ==
  ASSUME IvInv, NEW w \in Writers, ClaimEpoch(w), wManifest[w].id + 1 \in DOMAIN manifest
  PROVE IvInv'
<1> DEFINE st == wState[w]  ep == wEpoch[w]  man == wManifest[w]  ld == wManifestLoad[w]
           nx == wNextWalId[w]  md == wMachineData[w]  rid == wReplayId[w]
           st2 == wState'[w]  ep2 == wEpoch'[w]  man2 == wManifest'[w]  ld2 == wManifestLoad'[w]
           nx2 == wNextWalId'[w]  md2 == wMachineData'[w]  rid2 == wReplayId'[w]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
           hist == auxWrittenEntries
<1>0. IvClaimEpochX(w)
  BY IvClaimX
<1>2. /\ IvW_NilS(st, man, ld)
      /\ IvW_ManS(man, lm, lw)
      /\ IvW_ChkS(ld)
      /\ IvW_ResetS(st, ld)
      /\ IvW_NPosS(nx)
      /\ IvW_EpS(st, ep, man, lm)
      /\ IvW_EpEqS(st, ep, man)
      /\ IvW_EpValS(st, ep, man, ld)
      /\ IvW_CBS(st, man, lm, bmid)
      /\ IvW_FenS(st, ep, lm)
      /\ IvW_NxAS(st, nx, lw)
      /\ IvW_NxBS(st, nx, lw)
      /\ IvW_ClaimS(st, man, nx)
      /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wal)
      /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist)
      /\ IvW_NFS(st, man, ep, ld, lm)
      /\ IvO_ManS(st, man, ep, lm)
      /\ IvO_RepS(st, man, ep, nx, lm)
      /\ IvO_FrontS(st, man, ep, nx, lm, lw)
      /\ IvO_ValidS(st, man, ep, ld, lm)
      /\ IvO_NFS(st, man, ep, lm)
      /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
      /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
      /\ IvW_NotNFS(st)
  BY IvWOld, IvTP!SMTT("r10") DEF IvWInvS
<1>3. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin WALObjectType /\ NIL \notin Seq(Values)
      /\ bmid \in Nat /\ bmid < lm.id /\ lm.replayAfterWalId >= 1 /\ lm.replayAfterWalId <= lw + 1 /\ lw \in Nat
      /\ ld \in [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]
      /\ man \in ManifestType \cup {NIL} /\ ep \in Nat /\ nx \in Nat /\ md \in Seq(Values) /\ rid \in Nat
      /\ hist \in Seq(HistoryEntryType)
      /\ man \in ManifestType /\ man # NIL
      /\ man.id + 1 \in DOMAIN manifest
  BY SentinelDomain, IvFacts, IvWType, IvCodesLem, <1>0, IvTP!SMTT("r10") DEF BoundaryType, IvCodes, IvClaimEpochX
<1>9. /\ UNCHANGED <<manifest, boundary, wal, snapshot, gcType, gcState, gcLastWalId,
                     gcBoundary, gcManifest, auxUsedValues, auxWrittenEntries>>
      /\ wState' = [wState EXCEPT ![w] = wState'[w]]
      /\ wEpoch' = [wEpoch EXCEPT ![w] = wEpoch'[w]]
      /\ wManifest' = [wManifest EXCEPT ![w] = wManifest'[w]]
      /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] = wManifestLoad'[w]]
      /\ wNextWalId' = [wNextWalId EXCEPT ![w] = wNextWalId'[w]]
      /\ wMachineData' = [wMachineData EXCEPT ![w] = wMachineData'[w]]
      /\ wReplayId' = [wReplayId EXCEPT ![w] = wReplayId'[w]]
  BY <1>3, <1>0, IvTP!SMTT("r10") DEF IvClaimEpochX, IvExtF, IvInv, TypeOK, storeVars, gcVars, auxVars
<1>4. /\ st = CLAIM_EPOCH
      /\ \/ st2 = IDLE /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
  BY <1>3, <1>0, IvTP!SMTT("r10") DEF IvClaimEpochX, IvExtF, IvInv, TypeOK
<1>5. /\ IvWLocType(st2, ep2, man2, ld2, nx2, md2, rid2)
      /\ IvWInvS(st2, ep2, man2, ld2, nx2, md2, rid2, lm, lw, bmid, wal, snapshot, hist)
      /\ IvLocOK(st, ep, man, ld, nx, st2, ep2, man2, ld2, nx2, lm, bmid)
  <2>1. CASE st = CLAIM_EPOCH /\ st2 = IDLE /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_ChkS(ld)
          /\ IvW_NPosS(nx)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_ResetS(IDLE, ld)
          /\ IvW_EpS(IDLE, ep, man, lm)
          /\ IvW_EpEqS(IDLE, ep, man)
          /\ IvW_EpValS(IDLE, ep, man, ld)
          /\ IvW_CBS(IDLE, man, lm, bmid)
          /\ IvW_FenS(IDLE, ep, lm)
          /\ IvW_NxAS(IDLE, nx, lw)
          /\ IvW_NxBS(IDLE, nx, lw)
          /\ IvW_ClaimS(IDLE, man, nx)
          /\ IvW_FrontS(IDLE, man, ep, ld, nx, lm, lw, wal)
          /\ IvW_HistS(IDLE, man, ep, ld, nx, md, lm, hist)
          /\ IvW_NFS(IDLE, man, ep, ld, lm)
          /\ IvO_ManS(IDLE, man, ep, lm)
          /\ IvO_RepS(IDLE, man, ep, nx, lm)
          /\ IvO_FrontS(IDLE, man, ep, nx, lm, lw)
          /\ IvO_ValidS(IDLE, man, ep, ld, lm)
          /\ IvO_NFS(IDLE, man, ep, lm)
          /\ IvO_ReplayS(IDLE, man, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(IDLE, man, ep, nx, md, lm, snapshot)
          /\ IvW_NotNFS(IDLE)
      BY <2>1, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(IDLE, man, ld)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvWInvS(IDLE, ep, man, ld, nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, IvTP!SMTT("r10") DEF IvWInvS
    <3>5. IvWLocType(IDLE, ep, man, ld, nx, md, rid)
      BY <2>1, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes
    <3>6. IvLocOK(st, ep, man, ld, nx, IDLE, ep, man, ld, nx, lm, bmid)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3> QED BY <3>4, <3>5, <3>6, <2>1, IvTP!SMTT("r10")
  <2> QED BY <1>4, <2>1, IvTP!SMTT("r10")
<1> QED BY <1>9, <1>5, IvLocalStep2, IvTP!SMTT("r10")

LEMMA IvStepCommitA ==
  ASSUME IvInv, NEW w \in Writers, CommitSnapshot(w), wManifest[w].id + 1 \in DOMAIN manifest
  PROVE IvInv'
<1> DEFINE st == wState[w]  ep == wEpoch[w]  man == wManifest[w]  ld == wManifestLoad[w]
           nx == wNextWalId[w]  md == wMachineData[w]  rid == wReplayId[w]
           st2 == wState'[w]  ep2 == wEpoch'[w]  man2 == wManifest'[w]  ld2 == wManifestLoad'[w]
           nx2 == wNextWalId'[w]  md2 == wMachineData'[w]  rid2 == wReplayId'[w]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
           hist == auxWrittenEntries
<1>0. IvCommitX(w)
  BY IvCommitXL
<1>2. /\ IvW_NilS(st, man, ld)
      /\ IvW_ManS(man, lm, lw)
      /\ IvW_ChkS(ld)
      /\ IvW_ResetS(st, ld)
      /\ IvW_NPosS(nx)
      /\ IvW_EpS(st, ep, man, lm)
      /\ IvW_EpEqS(st, ep, man)
      /\ IvW_EpValS(st, ep, man, ld)
      /\ IvW_CBS(st, man, lm, bmid)
      /\ IvW_FenS(st, ep, lm)
      /\ IvW_NxAS(st, nx, lw)
      /\ IvW_NxBS(st, nx, lw)
      /\ IvW_ClaimS(st, man, nx)
      /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wal)
      /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist)
      /\ IvW_NFS(st, man, ep, ld, lm)
      /\ IvO_ManS(st, man, ep, lm)
      /\ IvO_RepS(st, man, ep, nx, lm)
      /\ IvO_FrontS(st, man, ep, nx, lm, lw)
      /\ IvO_ValidS(st, man, ep, ld, lm)
      /\ IvO_NFS(st, man, ep, lm)
      /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
      /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
      /\ IvW_NotNFS(st)
  BY IvWOld, IvTP!SMTT("r10") DEF IvWInvS
<1>3. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin WALObjectType /\ NIL \notin Seq(Values)
      /\ bmid \in Nat /\ bmid < lm.id /\ lm.replayAfterWalId >= 1 /\ lm.replayAfterWalId <= lw + 1 /\ lw \in Nat
      /\ ld \in [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]
      /\ man \in ManifestType \cup {NIL} /\ ep \in Nat /\ nx \in Nat /\ md \in Seq(Values) /\ rid \in Nat
      /\ hist \in Seq(HistoryEntryType)
      /\ man \in ManifestType /\ man # NIL
      /\ man.id + 1 \in DOMAIN manifest
      /\ lm.id + 1 \notin DOMAIN manifest
      /\ ld = IvResetLoad
  BY SentinelDomain, IvFacts, IvWType, IvCodesLem, <1>0, <1>2, IvTP!SMTT("r10") DEF BoundaryType, IvCodes, IvCommitX, IvW_ResetS, IvValidate
<1>9. /\ UNCHANGED <<manifest, boundary, wal, snapshot, gcType, gcState, gcLastWalId,
                     gcBoundary, gcManifest, auxUsedValues, auxWrittenEntries>>
      /\ wState' = [wState EXCEPT ![w] = wState'[w]]
      /\ wEpoch' = [wEpoch EXCEPT ![w] = wEpoch'[w]]
      /\ wManifest' = [wManifest EXCEPT ![w] = wManifest'[w]]
      /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] = wManifestLoad'[w]]
      /\ wNextWalId' = [wNextWalId EXCEPT ![w] = wNextWalId'[w]]
      /\ wMachineData' = [wMachineData EXCEPT ![w] = wMachineData'[w]]
      /\ wReplayId' = [wReplayId EXCEPT ![w] = wReplayId'[w]]
  BY <1>3, <1>0, IvTP!SMTT("r10") DEF IvCommitX, IvExtF, IvInv, TypeOK, storeVars, gcVars, auxVars
<1>4. /\ st = COMMIT_SNAPSHOT
      /\ \/ st2 = FENCED /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
  BY <1>3, <1>0, IvTP!SMTT("r10") DEF IvCommitX, IvExtF, IvInv, TypeOK
<1>5. /\ IvWLocType(st2, ep2, man2, ld2, nx2, md2, rid2)
      /\ IvWInvS(st2, ep2, man2, ld2, nx2, md2, rid2, lm, lw, bmid, wal, snapshot, hist)
      /\ IvLocOK(st, ep, man, ld, nx, st2, ep2, man2, ld2, nx2, lm, bmid)
  <2>1. CASE st = COMMIT_SNAPSHOT /\ st2 = FENCED /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_ChkS(ld)
          /\ IvW_NPosS(nx)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_EpS(FENCED, ep, man, lm)
          /\ IvW_EpEqS(FENCED, ep, man)
          /\ IvW_EpValS(FENCED, ep, man, ld)
          /\ IvW_CBS(FENCED, man, lm, bmid)
          /\ IvW_NxAS(FENCED, nx, lw)
          /\ IvW_NxBS(FENCED, nx, lw)
          /\ IvW_ClaimS(FENCED, man, nx)
          /\ IvW_FrontS(FENCED, man, ep, ld, nx, lm, lw, wal)
          /\ IvW_HistS(FENCED, man, ep, ld, nx, md, lm, hist)
          /\ IvW_NFS(FENCED, man, ep, ld, lm)
          /\ IvO_ManS(FENCED, man, ep, lm)
          /\ IvO_RepS(FENCED, man, ep, nx, lm)
          /\ IvO_FrontS(FENCED, man, ep, nx, lm, lw)
          /\ IvO_ValidS(FENCED, man, ep, ld, lm)
          /\ IvO_NFS(FENCED, man, ep, lm)
          /\ IvO_ReplayS(FENCED, man, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(FENCED, man, ep, nx, md, lm, snapshot)
          /\ IvW_NotNFS(FENCED)
      BY <2>1, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(FENCED, man, ld)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ResetS(FENCED, ld)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvW_FenS(FENCED, ep, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_FenS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvW_EpS, IvO_ManS, ManifestType
    <3>6. IvWInvS(FENCED, ep, man, ld, nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, IvTP!SMTT("r10") DEF IvWInvS
    <3>7. IvWLocType(FENCED, ep, man, ld, nx, md, rid)
      BY <2>1, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes
    <3>9. IvLoc1(st, man, ep, FENCED, man, ep, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc1, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvO_ManS
    <3>10. IvLoc2(st, ep, man, ld, nx, FENCED, ep, man, ld, nx, lm, bmid)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc2, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvO_ManS
    <3>11. IvLoc3(st, man, ep, FENCED, man, ep, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc3, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvO_ManS
    <3>12. IvLoc4(st, ep, man, ld, nx, FENCED, ep, man, ld, nx, lm)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvO_ManS
    <3>8. IvLocOK(st, ep, man, ld, nx, FENCED, ep, man, ld, nx, lm, bmid)
      BY <3>9, <3>10, <3>11, <3>12, IvTP!SMTT("r10") DEF IvLocOK
    <3> QED BY <3>6, <3>7, <3>8, <2>1, IvTP!SMTT("r10")
  <2> QED BY <1>4, <2>1, IvTP!SMTT("r10")
<1> QED BY <1>9, <1>5, IvLocalStep2, IvTP!SMTT("r10")

LEMMA IvStepStartGC ==
  ASSUME IvInv, NEW gc \in GarbageCollectors, StartGC(gc)
  PROVE IvInv'
<1> DEFINE gst == gcState[gc]  gty == gcType[gc]  glw == gcLastWalId[gc]  gbd == gcBoundary[gc]  gman == gcManifest[gc]
           gst2 == gcState'[gc]  gty2 == gcType'[gc]  glw2 == gcLastWalId'[gc]  gbd2 == gcBoundary'[gc]  gman2 == gcManifest'[gc]
           lm == ReadLastManifest  lw == LastWalId
<1>1. /\ IvG_TyS(gst, gty) /\ IvG_ManS(gst, gman, lm) /\ IvG_BndS(gst, gbd, boundary)
      /\ IvG_AdvS(gst, gbd, gman) /\ IvG_DelS(gst, gty, gbd, boundary) /\ IvG_LwS(glw, lw)
      /\ IvGLocType(gty, gst, glw, gbd, gman)
  BY IvGOld, IvTP!SMTT("r10")
<1>2. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin BoundaryType /\ boundary \in BoundaryType
      /\ boundary.manifestId < lm.id /\ lw \in Nat
  BY IvFacts, SentinelDomain, IvTP!SMTT("r10")
<1>3. /\ gst = IDLE /\ gty2 \in {MANIFEST_GC, WAL_GC} /\ gman2 = lm /\ gst2 = LOAD_BOUNDARY /\ gbd2 = gbd /\ glw2 = glw
      /\ UNCHANGED <<manifest, boundary, wal, snapshot, wState, wEpoch, wManifest, wManifestLoad,
                     wNextWalId, wMachineData, wReplayId, auxUsedValues, auxWrittenEntries>>
      /\ gcType' = [gcType EXCEPT ![gc] = gty2] /\ gcState' = [gcState EXCEPT ![gc] = gst2]
      /\ gcLastWalId' = [gcLastWalId EXCEPT ![gc] = glw2] /\ gcBoundary' = [gcBoundary EXCEPT ![gc] = gbd2]
      /\ gcManifest' = [gcManifest EXCEPT ![gc] = gman2]
  BY IvTP!SMTT("r10") DEF StartGC, IvInv, TypeOK, storeVars, writerVars, auxVars
<1>4. IvGLocType(gty2, gst2, glw2, gbd2, gman2)
  BY <1>1, <1>2, <1>3, IvTP!SMTT("r10") DEF IvGLocType, IvGStates
<1>5. IvGcInvS(gst2, gty2, glw2, gbd2, gman2, lm, boundary, lw)
  BY <1>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS,
     IvG_DelS, IvG_LwS, IvCodes, ManifestType, BoundaryType
<1> QED BY <1>3, <1>4, <1>5, IvGcLocalStep, IvTP!SMTT("r10")

LEMMA IvStepLoadGcBoundary ==
  ASSUME IvInv, NEW gc \in GarbageCollectors, LoadGcBoundary(gc)
  PROVE IvInv'
<1> DEFINE gst == gcState[gc]  gty == gcType[gc]  glw == gcLastWalId[gc]  gbd == gcBoundary[gc]  gman == gcManifest[gc]
           gst2 == gcState'[gc]  gty2 == gcType'[gc]  glw2 == gcLastWalId'[gc]  gbd2 == gcBoundary'[gc]  gman2 == gcManifest'[gc]
           lm == ReadLastManifest  lw == LastWalId
<1>1. /\ IvG_TyS(gst, gty) /\ IvG_ManS(gst, gman, lm) /\ IvG_BndS(gst, gbd, boundary)
      /\ IvG_AdvS(gst, gbd, gman) /\ IvG_DelS(gst, gty, gbd, boundary) /\ IvG_LwS(glw, lw)
      /\ IvGLocType(gty, gst, glw, gbd, gman)
  BY IvGOld, IvTP!SMTT("r10")
<1>2. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin BoundaryType /\ boundary \in BoundaryType
      /\ boundary.manifestId < lm.id /\ lw \in Nat
  BY IvFacts, SentinelDomain, IvTP!SMTT("r10")
<1>3. /\ gst = LOAD_BOUNDARY /\ gty2 = gty /\ gman2 = gman /\ glw2 = glw
      /\ \/ gman.id <= boundary.manifestId /\ gst2 = IDLE /\ gbd2 = gbd
         \/ /\ gman.id > boundary.manifestId /\ gbd2 = boundary
            /\ gst2 = IF gty = MANIFEST_GC THEN COMPUTE_BOUNDARY ELSE FIND_LAST_WAL_ID
      /\ UNCHANGED <<manifest, boundary, wal, snapshot, wState, wEpoch, wManifest, wManifestLoad,
                     wNextWalId, wMachineData, wReplayId, auxUsedValues, auxWrittenEntries>>
      /\ gcType' = [gcType EXCEPT ![gc] = gty2] /\ gcState' = [gcState EXCEPT ![gc] = gst2]
      /\ gcLastWalId' = [gcLastWalId EXCEPT ![gc] = glw2] /\ gcBoundary' = [gcBoundary EXCEPT ![gc] = gbd2]
      /\ gcManifest' = [gcManifest EXCEPT ![gc] = gman2]
  BY IvTP!SMTT("r10") DEF LoadGcBoundary, IvInv, TypeOK, storeVars, writerVars, auxVars
<1>4. IvGLocType(gty2, gst2, glw2, gbd2, gman2)
  BY <1>1, <1>2, <1>3, IvTP!SMTT("r10") DEF IvGLocType, IvGStates
<1>5. IvGcInvS(gst2, gty2, glw2, gbd2, gman2, lm, boundary, lw)
  BY <1>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS,
     IvG_DelS, IvG_LwS, IvCodes, ManifestType, BoundaryType, IvGLocType
<1> QED BY <1>3, <1>4, <1>5, IvGcLocalStep, IvTP!SMTT("r10")

LEMMA IvStepComputeMax ==
  ASSUME IvInv, NEW gc \in GarbageCollectors, ComputeMaxManifestId(gc)
  PROVE IvInv'
<1> DEFINE gst == gcState[gc]  gty == gcType[gc]  glw == gcLastWalId[gc]  gbd == gcBoundary[gc]  gman == gcManifest[gc]
           gst2 == gcState'[gc]  gty2 == gcType'[gc]  glw2 == gcLastWalId'[gc]  gbd2 == gcBoundary'[gc]  gman2 == gcManifest'[gc]
           lm == ReadLastManifest  lw == LastWalId
<1>1. /\ IvG_TyS(gst, gty) /\ IvG_ManS(gst, gman, lm) /\ IvG_BndS(gst, gbd, boundary)
      /\ IvG_AdvS(gst, gbd, gman) /\ IvG_DelS(gst, gty, gbd, boundary) /\ IvG_LwS(glw, lw)
      /\ IvGLocType(gty, gst, glw, gbd, gman)
  BY IvGOld, IvTP!SMTT("r10")
<1>2. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin BoundaryType /\ boundary \in BoundaryType
      /\ boundary.manifestId < lm.id /\ lw \in Nat
  BY IvFacts, SentinelDomain, IvTP!SMTT("r10")
<1>3. /\ gst = COMPUTE_BOUNDARY /\ gty2 = gty /\ gman2 = gman /\ glw2 = glw /\ gst2 = ADVANCE_BOUNDARY
      /\ gbd2 = [gbd EXCEPT !.manifestId = MaxManifestId(gc)]
      /\ UNCHANGED <<manifest, boundary, wal, snapshot, wState, wEpoch, wManifest, wManifestLoad,
                     wNextWalId, wMachineData, wReplayId, auxUsedValues, auxWrittenEntries>>
      /\ gcType' = [gcType EXCEPT ![gc] = gty2] /\ gcState' = [gcState EXCEPT ![gc] = gst2]
      /\ gcLastWalId' = [gcLastWalId EXCEPT ![gc] = glw2] /\ gcBoundary' = [gcBoundary EXCEPT ![gc] = gbd2]
      /\ gcManifest' = [gcManifest EXCEPT ![gc] = gman2]
  BY IvTP!SMTT("r10") DEF ComputeMaxManifestId, IvInv, TypeOK, storeVars, writerVars, auxVars
<1>4. gman \in ManifestType /\ gman.id >= 1 /\ gbd \in BoundaryType
  BY <1>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvG_ManS, IvG_BndS, IvGLocType, IvCodes
<1>5. MaxManifestId(gc) \in Nat /\ MaxManifestId(gc) < gman.id
  BY <1>4, IvMaxMan, IvTP!SMTT("r10")
<1>6. IvGLocType(gty2, gst2, glw2, gbd2, gman2)
  BY <1>1, <1>3, <1>4, <1>5, IvTP!SMTT("r10") DEF IvGLocType, IvGStates, BoundaryType
<1>7. IvGcInvS(gst2, gty2, glw2, gbd2, gman2, lm, boundary, lw)
  BY <1>1, <1>2, <1>3, <1>4, <1>5, IvCodesLem, IvTP!SMTT("r10") DEF IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS,
     IvG_DelS, IvG_LwS, IvCodes, BoundaryType
<1> QED BY <1>3, <1>6, <1>7, IvGcLocalStep, IvTP!SMTT("r10")

LEMMA IvStepFindLastWalId ==
  ASSUME IvInv, NEW gc \in GarbageCollectors, FindLastWalId(gc)
  PROVE IvInv'
<1> DEFINE gst == gcState[gc]  gty == gcType[gc]  glw == gcLastWalId[gc]  gbd == gcBoundary[gc]  gman == gcManifest[gc]
           gst2 == gcState'[gc]  gty2 == gcType'[gc]  glw2 == gcLastWalId'[gc]  gbd2 == gcBoundary'[gc]  gman2 == gcManifest'[gc]
           lm == ReadLastManifest  lw == LastWalId
<1>1. /\ IvG_TyS(gst, gty) /\ IvG_ManS(gst, gman, lm) /\ IvG_BndS(gst, gbd, boundary)
      /\ IvG_AdvS(gst, gbd, gman) /\ IvG_DelS(gst, gty, gbd, boundary) /\ IvG_LwS(glw, lw)
      /\ IvGLocType(gty, gst, glw, gbd, gman)
  BY IvGOld, IvTP!SMTT("r10")
<1>2. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin BoundaryType /\ boundary \in BoundaryType
      /\ boundary.manifestId < lm.id /\ lw \in Nat
  BY IvFacts, SentinelDomain, IvTP!SMTT("r10")
<1>3. /\ gst = FIND_LAST_WAL_ID /\ gty2 = gty /\ gman2 = gman /\ glw2 = lw /\ gst2 = DELETE /\ gbd2 = gbd
      /\ UNCHANGED <<manifest, boundary, wal, snapshot, wState, wEpoch, wManifest, wManifestLoad,
                     wNextWalId, wMachineData, wReplayId, auxUsedValues, auxWrittenEntries>>
      /\ gcType' = [gcType EXCEPT ![gc] = gty2] /\ gcState' = [gcState EXCEPT ![gc] = gst2]
      /\ gcLastWalId' = [gcLastWalId EXCEPT ![gc] = glw2] /\ gcBoundary' = [gcBoundary EXCEPT ![gc] = gbd2]
      /\ gcManifest' = [gcManifest EXCEPT ![gc] = gman2]
  BY IvTP!SMTT("r10") DEF FindLastWalId, IvInv, TypeOK, storeVars, writerVars, auxVars
<1>4. IvGLocType(gty2, gst2, glw2, gbd2, gman2)
  BY <1>1, <1>2, <1>3, IvTP!SMTT("r10") DEF IvGLocType, IvGStates
<1>5. IvGcInvS(gst2, gty2, glw2, gbd2, gman2, lm, boundary, lw)
  BY <1>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS,
     IvG_DelS, IvG_LwS, IvCodes
<1> QED BY <1>3, <1>4, <1>5, IvGcLocalStep, IvTP!SMTT("r10")

LEMMA IvStepAdvanceLocal ==
  ASSUME IvInv, NEW gc \in GarbageCollectors, AdvanceGcBoundary(gc),
         ~(gcBoundary[gc].version = boundary.version /\ gcBoundary[gc].manifestId > boundary.manifestId)
  PROVE IvInv'
<1> DEFINE gst == gcState[gc]  gty == gcType[gc]  glw == gcLastWalId[gc]  gbd == gcBoundary[gc]  gman == gcManifest[gc]
           gst2 == gcState'[gc]  gty2 == gcType'[gc]  glw2 == gcLastWalId'[gc]  gbd2 == gcBoundary'[gc]  gman2 == gcManifest'[gc]
           lm == ReadLastManifest  lw == LastWalId
<1>1. /\ IvG_TyS(gst, gty) /\ IvG_ManS(gst, gman, lm) /\ IvG_BndS(gst, gbd, boundary)
      /\ IvG_AdvS(gst, gbd, gman) /\ IvG_DelS(gst, gty, gbd, boundary) /\ IvG_LwS(glw, lw)
      /\ IvGLocType(gty, gst, glw, gbd, gman)
  BY IvGOld, IvTP!SMTT("r10")
<1>2. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin BoundaryType /\ boundary \in BoundaryType
      /\ boundary.manifestId < lm.id /\ lw \in Nat
  BY IvFacts, SentinelDomain, IvTP!SMTT("r10")
<1>3. gst = ADVANCE_BOUNDARY /\ gbd \in BoundaryType /\ gbd.version <= boundary.version
  BY <1>1, IvCodesLem, IvTP!SMTT("r10") DEF AdvanceGcBoundary, IvG_BndS, IvGLocType, IvCodes
<1>4. /\ gty2 = gty /\ gman2 = gman /\ glw2 = glw /\ gbd2 = gbd /\ gst2 \in {IDLE, DONE}
      /\ UNCHANGED <<manifest, boundary, wal, snapshot, wState, wEpoch, wManifest, wManifestLoad,
                     wNextWalId, wMachineData, wReplayId, auxUsedValues, auxWrittenEntries>>
      /\ gcType' = [gcType EXCEPT ![gc] = gty2] /\ gcState' = [gcState EXCEPT ![gc] = gst2]
      /\ gcLastWalId' = [gcLastWalId EXCEPT ![gc] = glw2] /\ gcBoundary' = [gcBoundary EXCEPT ![gc] = gbd2]
      /\ gcManifest' = [gcManifest EXCEPT ![gc] = gman2]
  BY <1>2, <1>3, IvTP!SMTT("r10") DEF AdvanceGcBoundary, IvInv, TypeOK, BoundaryType, writerVars, auxVars
<1>5. IvGLocType(gty2, gst2, glw2, gbd2, gman2)
  BY <1>1, <1>4, IvTP!SMTT("r10") DEF IvGLocType, IvGStates
<1>6. IvGcInvS(gst2, gty2, glw2, gbd2, gman2, lm, boundary, lw)
  BY <1>1, <1>2, <1>3, <1>4, IvCodesLem, IvTP!SMTT("r10") DEF IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS,
     IvG_DelS, IvG_LwS, IvCodes, IvGLocType
<1> QED BY <1>4, <1>5, <1>6, IvGcLocalStep, IvTP!SMTT("r10")

LEMMA IvStepAdvanceGlobal ==
  ASSUME IvInv, NEW gc \in GarbageCollectors, AdvanceGcBoundary(gc),
         gcBoundary[gc].version = boundary.version, gcBoundary[gc].manifestId > boundary.manifestId
  PROVE IvInv'
<1> DEFINE gst == gcState[gc]  gty == gcType[gc]  glw == gcLastWalId[gc]  gbd == gcBoundary[gc]  gman == gcManifest[gc]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
           nb == [gbd EXCEPT !.version = @ + 1]
<1>1. /\ IvG_TyS(gst, gty) /\ IvG_ManS(gst, gman, lm) /\ IvG_BndS(gst, gbd, boundary)
      /\ IvG_AdvS(gst, gbd, gman) /\ IvG_DelS(gst, gty, gbd, boundary) /\ IvG_LwS(glw, lw)
      /\ IvGLocType(gty, gst, glw, gbd, gman)
  BY IvGOld, IvTP!SMTT("r10")
<1>2. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin BoundaryType /\ boundary \in BoundaryType
      /\ bmid < lm.id /\ lw \in Nat
  BY IvFacts, SentinelDomain, IvTP!SMTT("r10")
<1>3. /\ gst = ADVANCE_BOUNDARY /\ gbd \in BoundaryType /\ gman \in ManifestType
      /\ gbd.manifestId < gman.id /\ gman.id <= lm.id
  BY <1>1, <1>2, IvCodesLem, IvTP!SMTT("r10") DEF AdvanceGcBoundary, IvG_BndS, IvG_ManS, IvG_AdvS, IvGLocType, IvCodes
<1>4. /\ boundary' = nb /\ gcBoundary' = [gcBoundary EXCEPT ![gc] = nb]
      /\ gcState' = [gcState EXCEPT ![gc] = DELETE]
      /\ UNCHANGED <<manifest, wal, snapshot, wState, wEpoch, wManifest, wManifestLoad, wNextWalId,
                     wMachineData, wReplayId, auxUsedValues, auxWrittenEntries, gcManifest, gcLastWalId, gcType>>
  BY <1>3, IvTP!SMTT("r10") DEF AdvanceGcBoundary, writerVars, auxVars, BoundaryType
<1>5. /\ nb \in BoundaryType /\ nb.manifestId = gbd.manifestId /\ nb.version = boundary.version + 1
      /\ nb.manifestId > bmid /\ nb.manifestId < lm.id /\ nb # NIL
  BY <1>2, <1>3, IvTP!SMTT("r10") DEF BoundaryType, ManifestType
<1>6. ReadLastManifest' = lm /\ LastWalId' = lw /\ LastManifestId' = LastManifestId
  BY <1>4, IvTP!SMTT("r10") DEF ReadLastManifest, LastWalId, LastManifestId
<1>7. TypeOK'
  BY <1>4, <1>5, IvTP!SMTT("r10") DEF IvInv, TypeOK
<1>8. IvManInv'
  BY <1>4, <1>5, <1>6, <1>2, IvTP!SMTT("r10") DEF IvInv, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep, BoundaryType
<1>9. IvWalInv'
  BY <1>4, <1>6, IvTP!SMTT("r10") DEF IvInv, IvWalInv, IvL_Max, IvL_Rep, IvL_NH, IvL_HRange, IvL_HInc, IvL_DH, IvL_WH, IvL_Snap
<1>10. \A g \in GarbageCollectors : IvGcInv(g)'
  <2> SUFFICES ASSUME NEW g \in GarbageCollectors PROVE IvGcInv(g)'
    BY IvTP!SMTT("r10")
  <2>1. CASE g = gc
    BY <2>1, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, IvCodesLem, IvTP!SMTT("r10") DEF IvGcInv, IvGcInvS, IvG_TyS, IvG_ManS,
       IvG_BndS, IvG_AdvS, IvG_DelS, IvG_LwS, IvCodes, IvInv, TypeOK, BoundaryType
  <2>2. CASE g # gc
    <3>1. /\ IvG_TyS(gcState[g], gcType[g]) /\ IvG_ManS(gcState[g], gcManifest[g], lm)
          /\ IvG_BndS(gcState[g], gcBoundary[g], boundary) /\ IvG_AdvS(gcState[g], gcBoundary[g], gcManifest[g])
          /\ IvG_DelS(gcState[g], gcType[g], gcBoundary[g], boundary) /\ IvG_LwS(gcLastWalId[g], lw)
          /\ IvGLocType(gcType[g], gcState[g], gcLastWalId[g], gcBoundary[g], gcManifest[g])
      BY IvGOld, IvTP!SMTT("r10")
    <3>0. gcBoundary \in [GarbageCollectors -> BoundaryType \cup {NIL}]
          /\ gcState \in [GarbageCollectors -> {IDLE, LOAD_BOUNDARY, COMPUTE_BOUNDARY, ADVANCE_BOUNDARY, FIND_LAST_WAL_ID, DELETE, DONE}]
      BY IvTP!SMTT("r10") DEF IvInv, TypeOK
    <3>2. gcBoundary'[g] = gcBoundary[g] /\ gcState'[g] = gcState[g]
      BY <2>2, <1>4, <3>0, IvTP!SMTT("r10")
    <3>3. IvG_BndS(gcState[g], gcBoundary[g], nb)
      BY <3>1, <1>2, <1>5, IvTP!SMTT("r10") DEF IvG_BndS, IvGLocType, BoundaryType
    <3>4. IvG_DelS(gcState[g], gcType[g], gcBoundary[g], nb)
      BY <3>1, <1>2, <1>5, IvCodesLem, IvTP!SMTT("r10") DEF IvG_DelS, IvG_BndS, IvGLocType, BoundaryType, IvCodes
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <1>4, <1>6, IvTP!SMTT("r10") DEF IvGcInv, IvGcInvS
  <2> QED BY <2>1, <2>2, IvTP!SMTT("r10")
<1>11. \A u \in Writers : IvWInv(u)'
  <2> SUFFICES ASSUME NEW u \in Writers PROVE IvWInv(u)'
    BY IvTP!SMTT("r10")
  <2>1. IvWInvS(wState[u], wEpoch[u], wManifest[u], wManifestLoad[u], wNextWalId[u],
                wMachineData[u], wReplayId[u], lm, lw, bmid, wal, snapshot, auxWrittenEntries)
    BY IvWOld, IvTP!SMTT("r10")
  <2>2. IvW_CBS(wState[u], wManifest[u], lm, nb.manifestId)
    BY <2>1, <1>5, <1>2, IvWType, IvCodesLem, IvTP!SMTT("r10") DEF IvWInvS, IvW_CBS, ManifestType, BoundaryType, IvCodes
  <2> QED BY <2>1, <2>2, <1>4, <1>5, <1>6, IvTP!SMTT("r10") DEF IvWInv, IvWInvS
<1>12. IvPairInv'
  <2>1. \A u \in Writers : /\ (IvOwn(u)' <=> IvOwn(u)) /\ (IvLivePre(u)' => IvLivePre(u))
                           /\ (IvLivePost(u)' <=> IvLivePost(u)) /\ IvNext(u)' = IvNext(u)
                           /\ wState'[u] = wState[u]
    <3> SUFFICES ASSUME NEW u \in Writers
                 PROVE /\ (IvOwn(u)' <=> IvOwn(u)) /\ (IvLivePre(u)' => IvLivePre(u))
                       /\ (IvLivePost(u)' <=> IvLivePost(u)) /\ IvNext(u)' = IvNext(u)
                       /\ wState'[u] = wState[u]
      BY IvTP!SMTT("r10")
    <3>1. wManifest[u] \in ManifestType \cup {NIL}
      BY IvWType, IvTP!SMTT("r10")
    <3>2. wState[u] = CHECK_BOUNDARY => wManifest[u] \in ManifestType
      BY IvWType, IvCodesLem, IvTP!SMTT("r10") DEF IvCodes
    <3> QED BY <3>1, <3>2, <1>4, <1>5, <1>6, <1>2, IvTP!SMTT("r10") DEF IvOwn, IvLivePre, IvLivePost, IvNext,
       IvLivePreS, ManifestType, BoundaryType
  <2> QED BY <2>1, <1>6, IvTP!SMTT("r10") DEF IvInv, IvPairInv, IvP_Uniq, IvP_Pre, IvP_Post, IvP_Ex
<1> QED BY <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, IvTP!SMTT("r10") DEF IvInv

LEMMA IvStepDeleteManifest ==
  ASSUME IvInv, NEW gc \in GarbageCollectors, DeleteManifest(gc)
  PROVE IvInv'
<1> DEFINE gst == gcState[gc]  gty == gcType[gc]  glw == gcLastWalId[gc]  gbd == gcBoundary[gc]  gman == gcManifest[gc]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
<1>1. /\ IvG_TyS(gst, gty) /\ IvG_ManS(gst, gman, lm) /\ IvG_BndS(gst, gbd, boundary)
      /\ IvG_AdvS(gst, gbd, gman) /\ IvG_DelS(gst, gty, gbd, boundary) /\ IvG_LwS(glw, lw)
      /\ IvGLocType(gty, gst, glw, gbd, gman)
  BY IvGOld, IvTP!SMTT("r10")
<1>2. /\ lm \in ManifestType /\ boundary \in BoundaryType /\ bmid < lm.id
      /\ DOMAIN manifest \subseteq Nat /\ LastManifestId \in DOMAIN manifest
      /\ \A k \in DOMAIN manifest : k <= LastManifestId
      /\ \/ LastManifestId = 0 /\ lm.id = 1
         \/ LastManifestId >= 2 /\ lm.id = LastManifestId
  BY IvFacts, IvTP!SMTT("r10")
<1>3. 1 <= gbd.manifestId /\ gbd.manifestId <= bmid /\ gbd \in BoundaryType
  BY <1>1, IvCodesLem, IvTP!SMTT("r10") DEF DeleteManifest, IvG_DelS, IvG_BndS, IvGLocType, IvCodes
<1>4. PICK id \in DOMAIN manifest : /\ id <= gbd.manifestId
                                   /\ manifest' = [i \in (DOMAIN manifest \ {id}) |-> manifest[i]]
                                   /\ UNCHANGED <<gcLastWalId, boundary, wal, snapshot, writerVars, gcVars, auxVars>>
  BY IvTP!SMTT("r10") DEF DeleteManifest
<1>5. id # LastManifestId /\ id <= bmid
  BY <1>2, <1>3, <1>4, IvTP!SMTT("r10") DEF BoundaryType, ManifestType
<1>6. ReadLastManifest' = lm /\ LastManifestId' = LastManifestId
  BY <1>4, <1>5, IvLMDel, IvTP!SMTT("r10")
<1>7. UNCHANGED <<boundary, wal, snapshot, wState, wEpoch, wManifest, wManifestLoad, wNextWalId, wMachineData,
                  wReplayId, gcType, gcState, gcLastWalId, gcBoundary, gcManifest, auxUsedValues, auxWrittenEntries>>
  BY <1>4, IvTP!SMTT("r10") DEF writerVars, gcVars, auxVars
<1>8. LastWalId' = lw
  BY <1>7, IvTP!SMTT("r10") DEF LastWalId
<1>9. TypeOK'
  BY <1>4, <1>7, IvTP!SMTT("r10") DEF IvInv, TypeOK
<1>10. IvManInv'
  BY <1>2, <1>4, <1>5, <1>6, <1>7, IvTP!SMTT("r10") DEF IvInv, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep
<1>11. IvWalInv' /\ (\A g \in GarbageCollectors : IvGcInv(g)') /\ (\A u \in Writers : IvWInv(u)')
  BY <1>6, <1>7, <1>8, IvTP!SMTT("r10") DEF IvInv, IvWalInv, IvL_Max, IvL_Rep, IvL_NH, IvL_HRange, IvL_HInc, IvL_DH,
     IvL_WH, IvL_Snap, IvGcInv, IvWInv
<1>12. IvPairInv'
  <2>1. \A u \in Writers : /\ (IvOwn(u)' <=> IvOwn(u)) /\ (IvLivePre(u)' <=> IvLivePre(u))
                           /\ (IvLivePost(u)' <=> IvLivePost(u)) /\ IvNext(u)' = IvNext(u)
                           /\ wState'[u] = wState[u]
    BY <1>6, <1>7, IvTP!SMTT("r10") DEF IvOwn, IvLivePre, IvLivePost, IvNext
  <2> QED BY <2>1, <1>6, <1>8, IvTP!SMTT("r10") DEF IvInv, IvPairInv, IvP_Uniq, IvP_Pre, IvP_Post, IvP_Ex
<1> QED BY <1>9, <1>10, <1>11, <1>12, IvTP!SMTT("r10") DEF IvInv

LEMMA IvStepDeleteWal ==
  ASSUME IvInv, NEW gc \in GarbageCollectors, DeleteWalEntry(gc)
  PROVE IvInv'
<1> DEFINE gst == gcState[gc]  gty == gcType[gc]  glw == gcLastWalId[gc]  gbd == gcBoundary[gc]  gman == gcManifest[gc]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
<1>1. /\ IvG_TyS(gst, gty) /\ IvG_ManS(gst, gman, lm) /\ IvG_BndS(gst, gbd, boundary)
      /\ IvG_AdvS(gst, gbd, gman) /\ IvG_DelS(gst, gty, gbd, boundary) /\ IvG_LwS(glw, lw)
      /\ IvGLocType(gty, gst, glw, gbd, gman)
  BY IvGOld, IvTP!SMTT("r10")
<1>2. /\ lm \in ManifestType /\ lw \in Nat /\ DOMAIN wal \subseteq Nat
      /\ \A i \in lm.replayAfterWalId..lw : i \in DOMAIN wal
  BY IvFacts, IvTP!SMTT("r10")
<1>3. gst = DELETE /\ gman \in ManifestType /\ gman.replayAfterWalId <= lm.replayAfterWalId /\ glw <= lw /\ glw \in Nat
  BY <1>1, IvCodesLem, IvTP!SMTT("r10") DEF DeleteWalEntry, IvG_ManS, IvG_LwS, IvGLocType, IvCodes
<1>4. PICK id \in DOMAIN wal : /\ DeletableWalEntry(gc, id)
                              /\ wal' = [i \in (DOMAIN wal \ {id}) |-> wal[i]]
                              /\ UNCHANGED <<manifest, boundary, snapshot, writerVars, gcVars, auxVars>>
  BY IvTP!SMTT("r10") DEF DeleteWalEntry
<1>5. id < lm.replayAfterWalId /\ id < lw /\ wal[id].kind = DATA /\ id # lw
  BY <1>2, <1>3, <1>4, IvTP!SMTT("r10") DEF DeletableWalEntry, ManifestType
<1>6. UNCHANGED <<manifest, boundary, snapshot, wState, wEpoch, wManifest, wManifestLoad, wNextWalId, wMachineData,
                  wReplayId, gcType, gcState, gcLastWalId, gcBoundary, gcManifest, auxUsedValues, auxWrittenEntries>>
  BY <1>4, IvTP!SMTT("r10") DEF writerVars, gcVars, auxVars
<1>7. LastWalId' = lw /\ ReadLastManifest' = lm /\ LastManifestId' = LastManifestId
  BY <1>4, <1>5, <1>6, IvLWDel, IvTP!SMTT("r10") DEF ReadLastManifest, LastManifestId
<1>8. /\ DOMAIN wal' = DOMAIN wal \ {id}
      /\ \A i \in DOMAIN wal' : wal'[i] = wal[i]
  BY <1>4, IvTP!SMTT("r10")
<1>9. TypeOK'
  BY <1>6, <1>8, IvTP!SMTT("r10") DEF IvInv, TypeOK
<1>10. IvWalInv'
  <2>1. IvL_Max' /\ IvL_Rep' /\ IvL_HRange' /\ IvL_HInc'
    BY <1>2, <1>5, <1>6, <1>7, <1>8, IvFacts, IvTP!SMTT("r10") DEF IvInv, IvWalInv, IvL_Max, IvL_Rep, IvL_HRange, IvL_HInc
  <2>2. IvL_NH'
    BY <1>2, <1>5, <1>6, <1>7, <1>8, IvTP!SMTT("r10") DEF IvL_NH, ManifestType
  <2>3. IvL_DH'
    BY <1>6, <1>8, IvTP!SMTT("r10") DEF IvInv, IvWalInv, IvL_DH
  <2>4. IvL_WH'
    BY <1>2, <1>5, <1>6, <1>7, <1>8, IvTP!SMTT("r10") DEF IvInv, IvWalInv, IvL_WH, ManifestType, TypeOK, HistoryEntryType
  <2>5. IvL_Snap'
    BY <1>6, <1>7, IvTP!SMTT("r10") DEF IvInv, IvWalInv, IvL_Snap
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, IvTP!SMTT("r10") DEF IvWalInv
<1>11. IvManInv' /\ (\A g \in GarbageCollectors : IvGcInv(g)')
  BY <1>6, <1>7, IvTP!SMTT("r10") DEF IvInv, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep, IvGcInv
<1>12. \A u \in Writers : IvWInv(u)'
  <2> SUFFICES ASSUME NEW u \in Writers PROVE IvWInv(u)'
    BY IvTP!SMTT("r10")
  <2>1. IvWInvS(wState[u], wEpoch[u], wManifest[u], wManifestLoad[u], wNextWalId[u],
                wMachineData[u], wReplayId[u], lm, lw, bmid, wal, snapshot, auxWrittenEntries)
    BY IvWOld, IvTP!SMTT("r10")
  <2>2. IvW_FrontS(wState[u], wManifest[u], wEpoch[u], wManifestLoad[u], wNextWalId[u], lm, lw, wal')
    BY <2>1, <1>5, <1>8, IvCodesLem, IvTP!SMTT("r10") DEF IvWInvS, IvW_FrontS, IvCodes
  <2> QED BY <2>1, <2>2, <1>6, <1>7, IvTP!SMTT("r10") DEF IvWInv, IvWInvS
<1>13. IvPairInv'
  <2>1. \A u \in Writers : /\ (IvOwn(u)' <=> IvOwn(u)) /\ (IvLivePre(u)' <=> IvLivePre(u))
                           /\ (IvLivePost(u)' <=> IvLivePost(u)) /\ IvNext(u)' = IvNext(u)
                           /\ wState'[u] = wState[u]
    BY <1>6, <1>7, IvTP!SMTT("r10") DEF IvOwn, IvLivePre, IvLivePost, IvNext
  <2> QED BY <2>1, <1>7, IvTP!SMTT("r10") DEF IvInv, IvPairInv, IvP_Uniq, IvP_Pre, IvP_Post, IvP_Ex
<1> QED BY <1>9, <1>10, <1>11, <1>12, <1>13, IvTP!SMTT("r10") DEF IvInv

LEMMA IvStepDeleteSnap ==
  ASSUME IvInv, NEW gc \in GarbageCollectors, DeleteSnapshot(gc)
  PROVE IvInv'
<1> DEFINE gst == gcState[gc]  gty == gcType[gc]  glw == gcLastWalId[gc]  gbd == gcBoundary[gc]  gman == gcManifest[gc]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
<1>1. /\ IvG_TyS(gst, gty) /\ IvG_ManS(gst, gman, lm) /\ IvG_BndS(gst, gbd, boundary)
      /\ IvG_AdvS(gst, gbd, gman) /\ IvG_DelS(gst, gty, gbd, boundary) /\ IvG_LwS(glw, lw)
      /\ IvGLocType(gty, gst, glw, gbd, gman)
  BY IvGOld, IvTP!SMTT("r10")
<1>2. /\ lm \in ManifestType /\ lw \in Nat /\ lm.replayAfterWalId <= lw + 1
  BY IvFacts, IvTP!SMTT("r10")
<1>3. gst = DELETE /\ gman \in ManifestType /\ gman.replayAfterWalId <= lm.replayAfterWalId
  BY <1>1, IvCodesLem, IvTP!SMTT("r10") DEF DeleteSnapshot, IvG_ManS, IvGLocType, IvCodes
<1>4. PICK id \in DOMAIN snapshot : /\ DeletableSnapshot(gc, id)
                                   /\ snapshot' = [i \in (DOMAIN snapshot \ {id}) |-> snapshot[i]]
                                   /\ UNCHANGED <<boundary, wal, manifest, writerVars, gcVars, auxVars>>
  BY IvTP!SMTT("r10") DEF DeleteSnapshot
<1>5. id < lm.replayAfterWalId - 1 /\ id \in Nat
  BY <1>2, <1>3, <1>4, IvTP!SMTT("r10") DEF DeletableSnapshot, ManifestType, IvInv, TypeOK
<1>6. UNCHANGED <<manifest, boundary, wal, wState, wEpoch, wManifest, wManifestLoad, wNextWalId, wMachineData,
                  wReplayId, gcType, gcState, gcLastWalId, gcBoundary, gcManifest, auxUsedValues, auxWrittenEntries>>
  BY <1>4, IvTP!SMTT("r10") DEF writerVars, gcVars, auxVars
<1>7. LastWalId' = lw /\ ReadLastManifest' = lm /\ LastManifestId' = LastManifestId
  BY <1>6, IvTP!SMTT("r10") DEF ReadLastManifest, LastManifestId, LastWalId
<1>8. /\ DOMAIN snapshot' = DOMAIN snapshot \ {id}
      /\ \A i \in DOMAIN snapshot' : snapshot'[i] = snapshot[i]
  BY <1>4, IvTP!SMTT("r10")
<1>9. TypeOK'
  BY <1>6, <1>8, IvTP!SMTT("r10") DEF IvInv, TypeOK
<1>10. IvWalInv'
  <2>1. IvL_Snap'
    BY <1>2, <1>5, <1>6, <1>7, <1>8, IvTP!SMTT("r10") DEF IvInv, IvWalInv, IvL_Snap, ManifestType
  <2> QED BY <2>1, <1>6, <1>7, IvTP!SMTT("r10") DEF IvInv, IvWalInv, IvL_Max, IvL_Rep, IvL_NH, IvL_HRange, IvL_HInc, IvL_DH, IvL_WH
<1>11. IvManInv' /\ (\A g \in GarbageCollectors : IvGcInv(g)')
  BY <1>6, <1>7, IvTP!SMTT("r10") DEF IvInv, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep, IvGcInv
<1>12. \A u \in Writers : IvWInv(u)'
  <2> SUFFICES ASSUME NEW u \in Writers PROVE IvWInv(u)'
    BY IvTP!SMTT("r10")
  <2>1. IvWInvS(wState[u], wEpoch[u], wManifest[u], wManifestLoad[u], wNextWalId[u],
                wMachineData[u], wReplayId[u], lm, lw, bmid, wal, snapshot, auxWrittenEntries)
    BY IvWOld, IvTP!SMTT("r10")
  <2>2. wNextWalId[u] \in Nat
    BY IvWType, IvTP!SMTT("r10")
  <2>3. IvO_CommitS(wState[u], wManifest[u], wEpoch[u], wNextWalId[u], wMachineData[u], lm, snapshot')
    BY <2>1, <2>2, <1>2, <1>5, <1>8, IvCodesLem, IvTP!SMTT("r10") DEF IvWInvS, IvO_CommitS, IvO_FrontS, IvOwnS,
       IvActive, IvPost, IvNextS, IvCodes, ManifestType
  <2> QED BY <2>1, <2>3, <1>6, <1>7, IvTP!SMTT("r10") DEF IvWInv, IvWInvS
<1>13. IvPairInv'
  <2>1. \A u \in Writers : /\ (IvOwn(u)' <=> IvOwn(u)) /\ (IvLivePre(u)' <=> IvLivePre(u))
                           /\ (IvLivePost(u)' <=> IvLivePost(u)) /\ IvNext(u)' = IvNext(u)
                           /\ wState'[u] = wState[u]
    BY <1>6, <1>7, IvTP!SMTT("r10") DEF IvOwn, IvLivePre, IvLivePost, IvNext
  <2> QED BY <2>1, <1>7, IvTP!SMTT("r10") DEF IvInv, IvPairInv, IvP_Uniq, IvP_Pre, IvP_Post, IvP_Ex
<1> QED BY <1>9, <1>10, <1>11, <1>12, <1>13, IvTP!SMTT("r10") DEF IvInv

LEMMA IvStepWriteSnapshot ==
  ASSUME IvInv, NEW w \in Writers, WriteSnapshot(w)
  PROVE IvInv'
<1> DEFINE st == wState[w]  ep == wEpoch[w]  man == wManifest[w]  ld == wManifestLoad[w]
           nx == wNextWalId[w]  md == wMachineData[w]  rid == wReplayId[w]
           st2 == wState'[w]  ep2 == wEpoch'[w]  man2 == wManifest'[w]  ld2 == wManifestLoad'[w]
           nx2 == wNextWalId'[w]  md2 == wMachineData'[w]  rid2 == wReplayId'[w]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
           hist == auxWrittenEntries
<1>0. IvWriteSnapshotX(w)
  BY IvWriteSnapshotXL
<1>2. /\ IvW_NilS(st, man, ld)
      /\ IvW_ManS(man, lm, lw)
      /\ IvW_ChkS(ld)
      /\ IvW_ResetS(st, ld)
      /\ IvW_NPosS(nx)
      /\ IvW_EpS(st, ep, man, lm)
      /\ IvW_EpEqS(st, ep, man)
      /\ IvW_EpValS(st, ep, man, ld)
      /\ IvW_CBS(st, man, lm, bmid)
      /\ IvW_FenS(st, ep, lm)
      /\ IvW_NxAS(st, nx, lw)
      /\ IvW_NxBS(st, nx, lw)
      /\ IvW_ClaimS(st, man, nx)
      /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wal)
      /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist)
      /\ IvW_NFS(st, man, ep, ld, lm)
      /\ IvO_ManS(st, man, ep, lm)
      /\ IvO_RepS(st, man, ep, nx, lm)
      /\ IvO_FrontS(st, man, ep, nx, lm, lw)
      /\ IvO_ValidS(st, man, ep, ld, lm)
      /\ IvO_NFS(st, man, ep, lm)
      /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
      /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
      /\ IvW_NotNFS(st)
  BY IvWOld, IvTP!SMTT("r10") DEF IvWInvS
<1>3. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin WALObjectType /\ NIL \notin Seq(Values)
      /\ bmid \in Nat /\ bmid < lm.id /\ lm.replayAfterWalId >= 1 /\ lm.replayAfterWalId <= lw + 1 /\ lw \in Nat
      /\ ld \in [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]
      /\ man \in ManifestType \cup {NIL} /\ ep \in Nat /\ nx \in Nat /\ md \in Seq(Values) /\ rid \in Nat
      /\ hist \in Seq(HistoryEntryType)
      /\ man \in ManifestType /\ man # NIL
      /\ IvExtF(snapshot, nx - 1, md, snapshot')
      /\ nx - 1 \notin DOMAIN snapshot
      /\ nx >= 1
      /\ \A k \in DOMAIN snapshot : k \in Nat /\ snapshot[k] \in Seq(Values)
  BY SentinelDomain, IvFacts, IvWType, IvCodesLem, <1>0, <1>2, IvTP!SMTT("r10") DEF BoundaryType, IvCodes, IvWriteSnapshotX, IvW_NPosS, IvInv, TypeOK
<1>9. /\ UNCHANGED <<boundary, wal, gcType, gcState, gcLastWalId, gcBoundary, gcManifest,
                     auxUsedValues, auxWrittenEntries>>
      /\ ReadLastManifest' = ReadLastManifest
      /\ IvManInv'
      /\ \A id \in DOMAIN manifest' : id \in Nat /\ manifest'[id] \in ManifestType
      /\ \A k \in DOMAIN snapshot : k \in DOMAIN snapshot' /\ snapshot'[k] = snapshot[k]
      /\ \A k \in DOMAIN snapshot' : k \in Nat /\ snapshot'[k] \in Seq(Values)
      /\ wState' = [wState EXCEPT ![w] = wState'[w]]
      /\ wEpoch' = [wEpoch EXCEPT ![w] = wEpoch'[w]]
      /\ wManifest' = [wManifest EXCEPT ![w] = wManifest'[w]]
      /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] = wManifestLoad'[w]]
      /\ wNextWalId' = [wNextWalId EXCEPT ![w] = wNextWalId'[w]]
      /\ wMachineData' = [wMachineData EXCEPT ![w] = wMachineData'[w]]
      /\ wReplayId' = [wReplayId EXCEPT ![w] = wReplayId'[w]]
  <2>1. UNCHANGED <<manifest, boundary>>
    BY <1>0, IvTP!SMTT("r10") DEF IvWriteSnapshotX
  <2>2. ReadLastManifest' = ReadLastManifest /\ LastManifestId' = LastManifestId
    BY <2>1, IvTP!SMTT("r10") DEF ReadLastManifest, LastManifestId
  <2>3. IvManInv'
    BY <2>1, <2>2, IvTP!SMTT("r10") DEF IvInv, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep
  <2>4. /\ \A k \in DOMAIN snapshot : k \in DOMAIN snapshot' /\ snapshot'[k] = snapshot[k]
        /\ \A k \in DOMAIN snapshot' : k \in Nat /\ snapshot'[k] \in Seq(Values)
    BY <1>3, IvTP!SMTT("r10") DEF IvExtF
  <2>5. \A id \in DOMAIN manifest' : id \in Nat /\ manifest'[id] \in ManifestType
    BY <2>1, IvTP!SMTT("r10") DEF IvInv, TypeOK
  <2> QED BY <1>0, <1>3, <2>1, <2>2, <2>3, <2>4, <2>5, IvTP!SMTT("r10") DEF IvWriteSnapshotX, IvInv, TypeOK, gcVars, auxVars
<1>4. /\ st = READY
      /\ \/ st2 = COMMIT_SNAPSHOT /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
  BY <1>3, <1>0, IvTP!SMTT("r10") DEF IvWriteSnapshotX, IvExtF, IvInv, TypeOK
<1>5. /\ IvWLocType(st2, ep2, man2, ld2, nx2, md2, rid2)
      /\ IvWInvS(st2, ep2, man2, ld2, nx2, md2, rid2, lm, lw, bmid, wal, snapshot', hist)
      /\ IvLocOK(st, ep, man, ld, nx, st2, ep2, man2, ld2, nx2, lm, bmid)
  <2>1. CASE st = READY /\ st2 = COMMIT_SNAPSHOT /\ ep2 = ep /\ man2 = man /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ManS(man, lm, lw)
          /\ IvW_ChkS(ld)
          /\ IvW_NPosS(nx)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_EpValS(COMMIT_SNAPSHOT, ep, man, ld)
          /\ IvW_CBS(COMMIT_SNAPSHOT, man, lm, bmid)
          /\ IvW_FenS(COMMIT_SNAPSHOT, ep, lm)
          /\ IvW_NxAS(COMMIT_SNAPSHOT, nx, lw)
          /\ IvW_NxBS(COMMIT_SNAPSHOT, nx, lw)
          /\ IvW_ClaimS(COMMIT_SNAPSHOT, man, nx)
          /\ IvW_NFS(COMMIT_SNAPSHOT, man, ep, ld, lm)
          /\ IvO_RepS(COMMIT_SNAPSHOT, man, ep, nx, lm)
          /\ IvO_ValidS(COMMIT_SNAPSHOT, man, ep, ld, lm)
          /\ IvO_NFS(COMMIT_SNAPSHOT, man, ep, lm)
          /\ IvO_ReplayS(COMMIT_SNAPSHOT, man, ep, nx, md, rid, lm, hist)
          /\ IvW_NotNFS(COMMIT_SNAPSHOT)
      BY <2>1, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_NFS, IvO_RepS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(COMMIT_SNAPSHOT, man, ld)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ResetS(COMMIT_SNAPSHOT, ld)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>5. IvW_EpS(COMMIT_SNAPSHOT, ep, man, lm)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_EpEqS(COMMIT_SNAPSHOT, ep, man)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpEqS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>7. IvW_FrontS(COMMIT_SNAPSHOT, man, ep, ld, nx, lm, lw, wal)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvW_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>8. IvW_HistS(COMMIT_SNAPSHOT, man, ep, ld, nx, md, lm, hist)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvW_HistS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>9. IvO_ManS(COMMIT_SNAPSHOT, man, ep, lm)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>10. IvO_FrontS(COMMIT_SNAPSHOT, man, ep, nx, lm, lw)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvO_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>11. IvO_CommitS(COMMIT_SNAPSHOT, man, ep, nx, md, lm, snapshot')
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvO_CommitS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, IvExtF
    <3>12. IvWInvS(COMMIT_SNAPSHOT, ep, man, ld, nx, md, rid, lm, lw, bmid, wal, snapshot', hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, <3>10, <3>11, IvTP!SMTT("r10") DEF IvWInvS
    <3>13. IvWLocType(COMMIT_SNAPSHOT, ep, man, ld, nx, md, rid)
      BY <2>1, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes
    <3>14. IvLocOK(st, ep, man, ld, nx, COMMIT_SNAPSHOT, ep, man, ld, nx, lm, bmid)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3> QED BY <3>12, <3>13, <3>14, <2>1, IvTP!SMTT("r10")
  <2> QED BY <1>4, <2>1, IvTP!SMTT("r10")
<1> QED BY <1>9, <1>5, IvLocalStepG, IvTP!SMTT("r10")

LEMMA IvStepClaimB2 ==
  ASSUME IvInv, NEW w \in Writers, ClaimEpoch(w), wManifest[w].id + 1 \notin DOMAIN manifest, wManifest[w].id + 1 < LastManifestId
  PROVE IvInv'
<1> DEFINE st == wState[w]  ep == wEpoch[w]  man == wManifest[w]  ld == wManifestLoad[w]
           nx == wNextWalId[w]  md == wMachineData[w]  rid == wReplayId[w]
           st2 == wState'[w]  ep2 == wEpoch'[w]  man2 == wManifest'[w]  ld2 == wManifestLoad'[w]
           nx2 == wNextWalId'[w]  md2 == wMachineData'[w]  rid2 == wReplayId'[w]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
           hist == auxWrittenEntries
           nman == [man EXCEPT !.id = man.id + 1, !.writerEpoch = @ + 1]
<1>0. IvClaimEpochX(w)
  BY IvClaimX
<1>2. /\ IvW_NilS(st, man, ld)
      /\ IvW_ManS(man, lm, lw)
      /\ IvW_ChkS(ld)
      /\ IvW_ResetS(st, ld)
      /\ IvW_NPosS(nx)
      /\ IvW_EpS(st, ep, man, lm)
      /\ IvW_EpEqS(st, ep, man)
      /\ IvW_EpValS(st, ep, man, ld)
      /\ IvW_CBS(st, man, lm, bmid)
      /\ IvW_FenS(st, ep, lm)
      /\ IvW_NxAS(st, nx, lw)
      /\ IvW_NxBS(st, nx, lw)
      /\ IvW_ClaimS(st, man, nx)
      /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wal)
      /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist)
      /\ IvW_NFS(st, man, ep, ld, lm)
      /\ IvO_ManS(st, man, ep, lm)
      /\ IvO_RepS(st, man, ep, nx, lm)
      /\ IvO_FrontS(st, man, ep, nx, lm, lw)
      /\ IvO_ValidS(st, man, ep, ld, lm)
      /\ IvO_NFS(st, man, ep, lm)
      /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
      /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
      /\ IvW_NotNFS(st)
  BY IvWOld, IvTP!SMTT("r10") DEF IvWInvS
<1>3. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin WALObjectType /\ NIL \notin Seq(Values)
      /\ bmid \in Nat /\ bmid < lm.id /\ lm.replayAfterWalId >= 1 /\ lm.replayAfterWalId <= lw + 1 /\ lw \in Nat
      /\ ld \in [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]
      /\ man \in ManifestType \cup {NIL} /\ ep \in Nat /\ nx \in Nat /\ md \in Seq(Values) /\ rid \in Nat
      /\ hist \in Seq(HistoryEntryType)
      /\ man \in ManifestType /\ man # NIL
      /\ man.id + 1 \notin DOMAIN manifest
      /\ man.id + 1 < LastManifestId
      /\ man.id + 1 \in Nat
      /\ man.id + 1 >= 2
      /\ man.id + 1 <= bmid
      /\ man.id + 1 < lm.id
      /\ IvExtF(manifest, man.id + 1, nman, manifest')
      /\ nman \in ManifestType
      /\ nman # NIL
      /\ nman.id = man.id + 1 /\ nman.replayAfterWalId = man.replayAfterWalId
      /\ \A k \in DOMAIN manifest : k \in Nat /\ manifest[k] \in ManifestType
  BY SentinelDomain, IvFacts, IvWType, IvCodesLem, <1>0, <1>2, IvFacts, IvTP!SMTT("r10") DEF BoundaryType, IvCodes, IvClaimEpochX, IvW_ManS, IvW_NilS, IvInv, TypeOK, IvManInv, IvM_Hole, ManifestType, IvClaimEpochX
<1>9. /\ UNCHANGED <<boundary, wal, gcType, gcState, gcLastWalId, gcBoundary, gcManifest,
                     auxUsedValues, auxWrittenEntries>>
      /\ ReadLastManifest' = ReadLastManifest
      /\ IvManInv'
      /\ \A id \in DOMAIN manifest' : id \in Nat /\ manifest'[id] \in ManifestType
      /\ \A k \in DOMAIN snapshot : k \in DOMAIN snapshot' /\ snapshot'[k] = snapshot[k]
      /\ \A k \in DOMAIN snapshot' : k \in Nat /\ snapshot'[k] \in Seq(Values)
      /\ wState' = [wState EXCEPT ![w] = wState'[w]]
      /\ wEpoch' = [wEpoch EXCEPT ![w] = wEpoch'[w]]
      /\ wManifest' = [wManifest EXCEPT ![w] = wManifest'[w]]
      /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] = wManifestLoad'[w]]
      /\ wNextWalId' = [wNextWalId EXCEPT ![w] = wNextWalId'[w]]
      /\ wMachineData' = [wMachineData EXCEPT ![w] = wMachineData'[w]]
      /\ wReplayId' = [wReplayId EXCEPT ![w] = wReplayId'[w]]
  <2>1. UNCHANGED <<boundary, snapshot>>
    BY <1>0, IvTP!SMTT("r10") DEF IvClaimEpochX
  <2>2. ReadLastManifest' = ReadLastManifest /\ LastManifestId' = LastManifestId
    BY <1>3, IvLMExt, IvTP!SMTT("r10")
  <2>3. IvManInv'
    BY <1>3, <2>1, <2>2, IvTP!SMTT("r10") DEF IvInv, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep, IvExtF, ManifestType
  <2>4. \A id \in DOMAIN manifest' : id \in Nat /\ manifest'[id] \in ManifestType
    BY <1>3, IvTP!SMTT("r10") DEF IvExtF
  <2> QED BY <1>0, <1>3, <2>1, <2>2, <2>3, <2>4, IvTP!SMTT("r10") DEF IvClaimEpochX, IvInv, TypeOK, gcVars, auxVars
<1>4. /\ st = CLAIM_EPOCH
      /\ \/ st2 = CHECK_BOUNDARY /\ ep2 = ep /\ man2 = nman /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
  BY <1>3, <1>0, IvTP!SMTT("r10") DEF IvClaimEpochX, IvExtF, IvInv, TypeOK
<1>5. /\ IvWLocType(st2, ep2, man2, ld2, nx2, md2, rid2)
      /\ IvWInvS(st2, ep2, man2, ld2, nx2, md2, rid2, lm, lw, bmid, wal, snapshot', hist)
      /\ IvLocOK(st, ep, man, ld, nx, st2, ep2, man2, ld2, nx2, lm, bmid)
  <2>1. CASE st = CLAIM_EPOCH /\ st2 = CHECK_BOUNDARY /\ ep2 = ep /\ man2 = nman /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ChkS(ld)
          /\ IvW_NPosS(nx)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_EpS(CHECK_BOUNDARY, ep, nman, lm)
          /\ IvW_EpEqS(CHECK_BOUNDARY, ep, nman)
          /\ IvW_EpValS(CHECK_BOUNDARY, ep, nman, ld)
          /\ IvW_FenS(CHECK_BOUNDARY, ep, lm)
          /\ IvW_NxBS(CHECK_BOUNDARY, nx, lw)
          /\ IvW_ClaimS(CHECK_BOUNDARY, nman, nx)
          /\ IvW_FrontS(CHECK_BOUNDARY, nman, ep, ld, nx, lm, lw, wal)
          /\ IvW_HistS(CHECK_BOUNDARY, nman, ep, ld, nx, md, lm, hist)
          /\ IvW_NFS(CHECK_BOUNDARY, nman, ep, ld, lm)
          /\ IvO_FrontS(CHECK_BOUNDARY, nman, ep, nx, lm, lw)
          /\ IvO_ValidS(CHECK_BOUNDARY, nman, ep, ld, lm)
          /\ IvO_NFS(CHECK_BOUNDARY, nman, ep, lm)
          /\ IvO_ReplayS(CHECK_BOUNDARY, nman, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(CHECK_BOUNDARY, nman, ep, nx, md, lm, snapshot')
          /\ IvW_NotNFS(CHECK_BOUNDARY)
      BY <2>1, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_FenS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(CHECK_BOUNDARY, nman, ld)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ManS(nman, lm, lw)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3>5. IvW_ResetS(CHECK_BOUNDARY, ld)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_CBS(CHECK_BOUNDARY, nman, lm, bmid)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvW_CBS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3>7. IvW_NxAS(CHECK_BOUNDARY, nx, lw)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NxAS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>8. IvO_ManS(CHECK_BOUNDARY, nman, ep, lm)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3>9. IvO_RepS(CHECK_BOUNDARY, nman, ep, nx, lm)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvO_RepS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3>10. IvWInvS(CHECK_BOUNDARY, ep, nman, ld, nx, md, rid, lm, lw, bmid, wal, snapshot', hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, IvTP!SMTT("r10") DEF IvWInvS
    <3>11. IvWLocType(CHECK_BOUNDARY, ep, nman, ld, nx, md, rid)
      BY <2>1, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes, ManifestType
    <3>12. IvLocOK(st, ep, man, ld, nx, CHECK_BOUNDARY, ep, nman, ld, nx, lm, bmid)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3> QED BY <3>10, <3>11, <3>12, <2>1, IvTP!SMTT("r10")
  <2> QED BY <1>4, <2>1, IvTP!SMTT("r10")
<1> QED BY <1>9, <1>5, IvLocalStepG, IvTP!SMTT("r10")

LEMMA IvStepCommitB2 ==
  ASSUME IvInv, NEW w \in Writers, CommitSnapshot(w), wManifest[w].id + 1 \notin DOMAIN manifest, wManifest[w].id + 1 < LastManifestId
  PROVE IvInv'
<1> DEFINE st == wState[w]  ep == wEpoch[w]  man == wManifest[w]  ld == wManifestLoad[w]
           nx == wNextWalId[w]  md == wMachineData[w]  rid == wReplayId[w]
           st2 == wState'[w]  ep2 == wEpoch'[w]  man2 == wManifest'[w]  ld2 == wManifestLoad'[w]
           nx2 == wNextWalId'[w]  md2 == wMachineData'[w]  rid2 == wReplayId'[w]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
           hist == auxWrittenEntries
           nman == [man EXCEPT !.id = man.id + 1, !.replayAfterWalId = nx - 1 + 1]
<1>0. IvCommitX(w)
  BY IvCommitXL
<1>2. /\ IvW_NilS(st, man, ld)
      /\ IvW_ManS(man, lm, lw)
      /\ IvW_ChkS(ld)
      /\ IvW_ResetS(st, ld)
      /\ IvW_NPosS(nx)
      /\ IvW_EpS(st, ep, man, lm)
      /\ IvW_EpEqS(st, ep, man)
      /\ IvW_EpValS(st, ep, man, ld)
      /\ IvW_CBS(st, man, lm, bmid)
      /\ IvW_FenS(st, ep, lm)
      /\ IvW_NxAS(st, nx, lw)
      /\ IvW_NxBS(st, nx, lw)
      /\ IvW_ClaimS(st, man, nx)
      /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wal)
      /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist)
      /\ IvW_NFS(st, man, ep, ld, lm)
      /\ IvO_ManS(st, man, ep, lm)
      /\ IvO_RepS(st, man, ep, nx, lm)
      /\ IvO_FrontS(st, man, ep, nx, lm, lw)
      /\ IvO_ValidS(st, man, ep, ld, lm)
      /\ IvO_NFS(st, man, ep, lm)
      /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
      /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
      /\ IvW_NotNFS(st)
  BY IvWOld, IvTP!SMTT("r10") DEF IvWInvS
<1>3. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin WALObjectType /\ NIL \notin Seq(Values)
      /\ bmid \in Nat /\ bmid < lm.id /\ lm.replayAfterWalId >= 1 /\ lm.replayAfterWalId <= lw + 1 /\ lw \in Nat
      /\ ld \in [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]
      /\ man \in ManifestType \cup {NIL} /\ ep \in Nat /\ nx \in Nat /\ md \in Seq(Values) /\ rid \in Nat
      /\ hist \in Seq(HistoryEntryType)
      /\ man \in ManifestType /\ man # NIL
      /\ man.id + 1 \notin DOMAIN manifest
      /\ man.id + 1 < LastManifestId
      /\ man.id + 1 \in Nat
      /\ man.id + 1 >= 2
      /\ man.id + 1 < lm.id
      /\ IvExtF(manifest, man.id + 1, nman, manifest')
      /\ nman \in ManifestType
      /\ nman # NIL
      /\ nman.id = man.id + 1 /\ nman.replayAfterWalId = nx /\ nman.writerEpoch = man.writerEpoch
      /\ nx <= lw + 1
      /\ nx >= 1
      /\ ~IvOwnS(st, man, ep, lm)
      /\ \A k \in DOMAIN manifest : k \in Nat /\ manifest[k] \in ManifestType
  BY SentinelDomain, IvFacts, IvWType, IvCodesLem, <1>0, <1>2, IvFacts, IvTP!SMTT("r10") DEF BoundaryType, IvCodes, IvCommitX, IvW_FrontS, IvW_NPosS, IvW_ManS, IvW_NilS, IvO_ManS, IvOwnS, IvLivePostS, IvNextS, IvInv, TypeOK, ManifestType, IvCommitX
<1>9. /\ UNCHANGED <<boundary, wal, gcType, gcState, gcLastWalId, gcBoundary, gcManifest,
                     auxUsedValues, auxWrittenEntries>>
      /\ ReadLastManifest' = ReadLastManifest
      /\ IvManInv'
      /\ \A id \in DOMAIN manifest' : id \in Nat /\ manifest'[id] \in ManifestType
      /\ \A k \in DOMAIN snapshot : k \in DOMAIN snapshot' /\ snapshot'[k] = snapshot[k]
      /\ \A k \in DOMAIN snapshot' : k \in Nat /\ snapshot'[k] \in Seq(Values)
      /\ wState' = [wState EXCEPT ![w] = wState'[w]]
      /\ wEpoch' = [wEpoch EXCEPT ![w] = wEpoch'[w]]
      /\ wManifest' = [wManifest EXCEPT ![w] = wManifest'[w]]
      /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] = wManifestLoad'[w]]
      /\ wNextWalId' = [wNextWalId EXCEPT ![w] = wNextWalId'[w]]
      /\ wMachineData' = [wMachineData EXCEPT ![w] = wMachineData'[w]]
      /\ wReplayId' = [wReplayId EXCEPT ![w] = wReplayId'[w]]
  <2>1. UNCHANGED <<boundary, snapshot>>
    BY <1>0, IvTP!SMTT("r10") DEF IvCommitX
  <2>2. ReadLastManifest' = ReadLastManifest /\ LastManifestId' = LastManifestId
    BY <1>3, IvLMExt, IvTP!SMTT("r10")
  <2>3. IvManInv'
    BY <1>3, <2>1, <2>2, IvTP!SMTT("r10") DEF IvInv, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep, IvExtF, ManifestType
  <2>4. \A id \in DOMAIN manifest' : id \in Nat /\ manifest'[id] \in ManifestType
    BY <1>3, IvTP!SMTT("r10") DEF IvExtF
  <2> QED BY <1>0, <1>3, <2>1, <2>2, <2>3, <2>4, IvTP!SMTT("r10") DEF IvCommitX, IvInv, TypeOK, gcVars, auxVars
<1>4. /\ st = COMMIT_SNAPSHOT
      /\ \/ st2 = READY /\ ep2 = ep /\ man2 = nman /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
  BY <1>3, <1>0, IvTP!SMTT("r10") DEF IvCommitX, IvExtF, IvInv, TypeOK
<1>5. /\ IvWLocType(st2, ep2, man2, ld2, nx2, md2, rid2)
      /\ IvWInvS(st2, ep2, man2, ld2, nx2, md2, rid2, lm, lw, bmid, wal, snapshot', hist)
      /\ IvLocOK(st, ep, man, ld, nx, st2, ep2, man2, ld2, nx2, lm, bmid)
  <2>1. CASE st = COMMIT_SNAPSHOT /\ st2 = READY /\ ep2 = ep /\ man2 = nman /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
    <3>1. /\ IvW_ChkS(ld)
          /\ IvW_NPosS(nx)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_EpValS(READY, ep, nman, ld)
          /\ IvW_CBS(READY, nman, lm, bmid)
          /\ IvW_FenS(READY, ep, lm)
          /\ IvW_NxAS(READY, nx, lw)
          /\ IvW_NxBS(READY, nx, lw)
          /\ IvW_ClaimS(READY, nman, nx)
          /\ IvW_NFS(READY, nman, ep, ld, lm)
          /\ IvO_RepS(READY, nman, ep, nx, lm)
          /\ IvO_ValidS(READY, nman, ep, ld, lm)
          /\ IvO_NFS(READY, nman, ep, lm)
          /\ IvO_ReplayS(READY, nman, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(READY, nman, ep, nx, md, lm, snapshot')
          /\ IvW_NotNFS(READY)
      BY <2>1, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_NFS, IvO_RepS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(READY, nman, ld)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ManS(nman, lm, lw)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3>5. IvW_ResetS(READY, ld)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_EpS(READY, ep, nman, lm)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3>7. IvW_EpEqS(READY, ep, nman)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpEqS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3>8. IvW_FrontS(READY, nman, ep, ld, nx, lm, lw, wal)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvW_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>9. IvW_HistS(READY, nman, ep, ld, nx, md, lm, hist)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvW_HistS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>10. IvO_ManS(READY, nman, ep, lm)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3>11. IvO_FrontS(READY, nman, ep, nx, lm, lw)
      BY <2>1, <1>2, <1>3, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvO_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>12. IvWInvS(READY, ep, nman, ld, nx, md, rid, lm, lw, bmid, wal, snapshot', hist)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, <3>10, <3>11, IvTP!SMTT("r10") DEF IvWInvS
    <3>13. IvWLocType(READY, ep, nman, ld, nx, md, rid)
      BY <2>1, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvWLocType, IvWStates, IvCodes, ManifestType
    <3>14. IvLocOK(st, ep, man, ld, nx, READY, ep, nman, ld, nx, lm, bmid)
      BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLocOK, IvLoc1, IvLoc2, IvLoc3, IvLoc4, IvCodes, IvOwnS, IvActive, IvPost, IvLivePreS, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3> QED BY <3>12, <3>13, <3>14, <2>1, IvTP!SMTT("r10")
  <2> QED BY <1>4, <2>1, IvTP!SMTT("r10")
<1> QED BY <1>9, <1>5, IvLocalStepG, IvTP!SMTT("r10")

LEMMA IvStepClaimB1 ==
  ASSUME IvInv, NEW w \in Writers, ClaimEpoch(w), wManifest[w].id + 1 \notin DOMAIN manifest,
         wManifest[w].id + 1 > LastManifestId
  PROVE IvInv'
<1>0. IvClaimEpochX(w)
  BY IvClaimX
<1> DEFINE st == wState[w]  ep == wEpoch[w]  man == wManifest[w]  ld == wManifestLoad[w]
           nx == wNextWalId[w]  md == wMachineData[w]  rid == wReplayId[w]
           st2 == wState'[w]  ep2 == wEpoch'[w]  man2 == wManifest'[w]  ld2 == wManifestLoad'[w]
           nx2 == wNextWalId'[w]  md2 == wMachineData'[w]  rid2 == wReplayId'[w]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
           hist == auxWrittenEntries
           nman == [man EXCEPT !.id = man.id + 1, !.writerEpoch = @ + 1]


<1>2. /\ IvW_NilS(st, man, ld)
      /\ IvW_ManS(man, lm, lw)
      /\ IvW_ChkS(ld)
      /\ IvW_ResetS(st, ld)
      /\ IvW_NPosS(nx)
      /\ IvW_EpS(st, ep, man, lm)
      /\ IvW_EpEqS(st, ep, man)
      /\ IvW_EpValS(st, ep, man, ld)
      /\ IvW_CBS(st, man, lm, bmid)
      /\ IvW_FenS(st, ep, lm)
      /\ IvW_NxAS(st, nx, lw)
      /\ IvW_NxBS(st, nx, lw)
      /\ IvW_ClaimS(st, man, nx)
      /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wal)
      /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist)
      /\ IvW_NFS(st, man, ep, ld, lm)
      /\ IvO_ManS(st, man, ep, lm)
      /\ IvO_RepS(st, man, ep, nx, lm)
      /\ IvO_FrontS(st, man, ep, nx, lm, lw)
      /\ IvO_ValidS(st, man, ep, ld, lm)
      /\ IvO_NFS(st, man, ep, lm)
      /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
      /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
      /\ IvW_NotNFS(st)
  BY IvWOld, IvTP!SMTT("r10") DEF IvWInvS
<1>3. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin WALObjectType /\ NIL \notin Seq(Values)
      /\ bmid \in Nat /\ bmid < lm.id /\ lm.replayAfterWalId >= 1 /\ lm.replayAfterWalId <= lw + 1 /\ lw \in Nat
      /\ ld \in [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]
      /\ man \in ManifestType \cup {NIL} /\ ep \in Nat /\ nx \in Nat /\ md \in Seq(Values) /\ rid \in Nat
      /\ hist \in Seq(HistoryEntryType)
      /\ man \in ManifestType /\ man # NIL
      /\ st = CLAIM_EPOCH
      /\ man.id >= 1 /\ man.id <= lm.id /\ (man.id = lm.id => man = lm)
      /\ man.replayAfterWalId <= nx
      /\ \A k \in DOMAIN manifest : k \in Nat /\ manifest[k] \in ManifestType
      /\ (LastManifestId = 0 /\ lm.id = 1) \/ (LastManifestId >= 2 /\ lm.id = LastManifestId)
      /\ \A k \in DOMAIN manifest : k <= LastManifestId
      /\ LastManifestId \in Nat
  BY SentinelDomain, IvFacts, IvWType, IvCodesLem, <1>0, <1>2, IvTP!SMTT("r10") DEF BoundaryType, IvCodes, IvClaimEpochX, IvW_ManS, IvW_NilS, IvW_ClaimS, IvInv, TypeOK, ManifestType, IvClaimEpochX
<1>4. man = lm
  BY <1>3, IvTP!SMTT("r10") DEF ManifestType
<1>5. /\ IvExtF(manifest, man.id + 1, nman, manifest')
      /\ wState' = [wState EXCEPT ![w] = CHECK_BOUNDARY] /\ wManifest' = [wManifest EXCEPT ![w] = nman]
      /\ UNCHANGED <<boundary, wal, snapshot, gcType, gcState, gcLastWalId, gcBoundary, gcManifest,
                     auxUsedValues, auxWrittenEntries, wEpoch, wManifestLoad, wNextWalId, wMachineData, wReplayId>>
  BY <1>0, IvTP!SMTT("r10") DEF IvClaimEpochX, gcVars, auxVars
<1>6. /\ nman \in ManifestType /\ nman # NIL /\ nman.id = lm.id + 1 /\ nman.writerEpoch = lm.writerEpoch + 1
      /\ nman.replayAfterWalId = lm.replayAfterWalId /\ man.id + 1 \in Nat /\ man.id + 1 >= 2
  BY <1>3, <1>4, IvTP!SMTT("r10") DEF ManifestType
<1>7. ReadLastManifest' = nman /\ LastManifestId' = man.id + 1
  BY <1>5, <1>6, IvLMExt, IvTP!SMTT("r10")
<1>8. LastWalId' = lw
  BY <1>5, IvTP!SMTT("r10") DEF LastWalId
<1>9. /\ st2 = CHECK_BOUNDARY /\ man2 = nman /\ ep2 = ep /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
      /\ \A u \in Writers \ {w} : IvSame(u)
  BY <1>5, IvTP!SMTT("r10") DEF IvInv, TypeOK, IvSame
<1>10. TypeOK'
  BY <1>5, <1>6, IvTP!SMTT("r10") DEF IvInv, TypeOK, IvExtF
<1>11. IvManInv'
  BY <1>3, <1>4, <1>5, <1>6, <1>7, IvTP!SMTT("r10") DEF IvInv, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep,
     IvExtF, ManifestType
<1>12. IvWalInv'
  BY <1>5, <1>6, <1>7, <1>8, IvTP!SMTT("r10") DEF IvInv, IvWalInv, IvL_Max, IvL_Rep, IvL_NH, IvL_HRange, IvL_HInc,
     IvL_DH, IvL_WH, IvL_Snap
<1>13. \A gc \in GarbageCollectors : IvGcInv(gc)'
  <2> SUFFICES ASSUME NEW gc \in GarbageCollectors PROVE IvGcInv(gc)'
    BY IvTP!SMTT("r10")
  <2>1. /\ IvG_TyS(gcState[gc], gcType[gc]) /\ IvG_ManS(gcState[gc], gcManifest[gc], lm)
        /\ IvG_BndS(gcState[gc], gcBoundary[gc], boundary) /\ IvG_AdvS(gcState[gc], gcBoundary[gc], gcManifest[gc])
        /\ IvG_DelS(gcState[gc], gcType[gc], gcBoundary[gc], boundary) /\ IvG_LwS(gcLastWalId[gc], lw)
        /\ IvGLocType(gcType[gc], gcState[gc], gcLastWalId[gc], gcBoundary[gc], gcManifest[gc])
    BY IvGOld, IvTP!SMTT("r10")
  <2>2. IvG_ManS(gcState[gc], gcManifest[gc], nman)
    BY <2>1, <1>3, <1>6, IvTP!SMTT("r10") DEF IvG_ManS, IvGLocType, ManifestType
  <2> QED BY <2>1, <2>2, <1>5, <1>7, <1>8, IvTP!SMTT("r10") DEF IvGcInv, IvGcInvS
<1>14. IvWInv(w)'
  <2>1. IvWInvS(CHECK_BOUNDARY, ep, nman, ld, nx, md, rid, nman, lw, bmid, wal, snapshot, hist)

    <3>1. /\ IvW_ChkS(ld)
          /\ IvW_NPosS(nx)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_EpS(CHECK_BOUNDARY, ep, nman, nman)
          /\ IvW_EpEqS(CHECK_BOUNDARY, ep, nman)
          /\ IvW_EpValS(CHECK_BOUNDARY, ep, nman, ld)
          /\ IvW_FenS(CHECK_BOUNDARY, ep, nman)
          /\ IvW_NxBS(CHECK_BOUNDARY, nx, lw)
          /\ IvW_ClaimS(CHECK_BOUNDARY, nman, nx)
          /\ IvW_FrontS(CHECK_BOUNDARY, nman, ep, ld, nx, nman, lw, wal)
          /\ IvW_HistS(CHECK_BOUNDARY, nman, ep, ld, nx, md, nman, hist)
          /\ IvW_NFS(CHECK_BOUNDARY, nman, ep, ld, nman)
          /\ IvO_FrontS(CHECK_BOUNDARY, nman, ep, nx, nman, lw)
          /\ IvO_ValidS(CHECK_BOUNDARY, nman, ep, ld, nman)
          /\ IvO_NFS(CHECK_BOUNDARY, nman, ep, nman)
          /\ IvO_ReplayS(CHECK_BOUNDARY, nman, ep, nx, md, rid, nman, hist)
          /\ IvO_CommitS(CHECK_BOUNDARY, nman, ep, nx, md, nman, snapshot)
          /\ IvW_NotNFS(CHECK_BOUNDARY)
      BY IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_FenS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(CHECK_BOUNDARY, nman, ld)
      BY <1>2, <1>3, <1>4, <1>6, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ManS(nman, nman, lw)
      BY <1>2, <1>3, <1>4, <1>6, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3>5. IvW_ResetS(CHECK_BOUNDARY, ld)
      BY <1>2, <1>3, <1>4, <1>6, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_CBS(CHECK_BOUNDARY, nman, nman, bmid)
      BY <1>2, <1>3, <1>4, <1>6, IvCodesLem, IvTP!SMTT("r10") DEF IvW_CBS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>7. IvW_NxAS(CHECK_BOUNDARY, nx, lw)
      BY <1>2, <1>3, <1>4, <1>6, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NxAS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>8. IvO_ManS(CHECK_BOUNDARY, nman, ep, nman)
      BY <1>2, <1>3, <1>4, <1>6, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>9. IvO_RepS(CHECK_BOUNDARY, nman, ep, nx, nman)
      BY <1>2, <1>3, <1>4, <1>6, IvCodesLem, IvTP!SMTT("r10") DEF IvO_RepS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, IvTP!SMTT("r10") DEF IvWInvS
  <2> QED BY <2>1, <1>7, <1>8, <1>9, <1>5, IvTP!SMTT("r10") DEF IvWInv
<1>15. \A u \in Writers \ {w} : /\ IvWInv(u)'
                                /\ ~IvOwn(u)'
                                /\ IvLivePost(u)' => IvLivePost(u)
                                /\ IvNext(u)' = IvNext(u)
  <2> SUFFICES ASSUME NEW u \in Writers \ {w}
               PROVE /\ IvWInv(u)'
                     /\ ~IvOwn(u)'
                     /\ IvLivePost(u)' => IvLivePost(u)
                     /\ IvNext(u)' = IvNext(u)
    BY IvTP!SMTT("r10")
  <2>1. IvWInvS(wState[u], wEpoch[u], wManifest[u], wManifestLoad[u], wNextWalId[u],
                wMachineData[u], wReplayId[u], lm, lw, bmid, wal, snapshot, hist)
    BY IvWOld, IvTP!SMTT("r10")
  <2>2. wManifest[u] \in ManifestType \cup {NIL} /\ wEpoch[u] \in Nat
    BY IvWType, IvTP!SMTT("r10")
  <2>3. /\ ~IvOwnS(wState[u], wManifest[u], wEpoch[u], nman)
        /\ wManifest[u] # nman
    BY <2>1, <2>2, <1>3, <1>6, IvTP!SMTT("r10") DEF IvWInvS, IvW_EpS, IvW_ManS, IvOwnS, ManifestType
  <2>7. /\ lm \in ManifestType /\ nman \in ManifestType /\ NIL \notin ManifestType
        /\ nman.id = lm.id + 1 /\ nman.writerEpoch >= lm.writerEpoch
        /\ (wState[u] = CHECK_BOUNDARY /\ wManifest[u] = lm) => nman.writerEpoch > lm.writerEpoch
    BY <1>3, <1>6, IvTP!SMTT("r10") DEF ManifestType
  <2>4. IvWInvS(wState[u], wEpoch[u], wManifest[u], wManifestLoad[u], wNextWalId[u],
                wMachineData[u], wReplayId[u], nman, lw, bmid, wal, snapshot, hist)
    BY <2>1, <2>2, <2>3, <2>7, IvOtherLmS, IvTP!Zenon
  <2>5. IvLivePostS(wState[u], wManifest[u], wEpoch[u], wManifestLoad[u], nman)
          => IvLivePostS(wState[u], wManifest[u], wEpoch[u], wManifestLoad[u], lm)
    BY <2>3, IvLiveLm, IvTP!SMTT("r10")
  <2>6. IvSame(u)
    BY <1>9, IvTP!SMTT("r10")
  <2> QED BY <2>3, <2>4, <2>5, <2>6, <1>5, <1>7, <1>8, IvTP!SMTT("r10") DEF IvWInv, IvSame, IvOwn, IvLivePost, IvNext
<1>16. IvPairInv'
  <2>1. IvOwn(w)' /\ ~IvLivePost(w)' /\ wState'[w] \notin IvPost
    BY <1>7, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvOwn, IvOwnS, IvLivePost, IvLivePostS, IvPost, IvCodes
  <2>2. IvP_Uniq' /\ IvP_Ex'
    BY <2>1, <1>15, IvTP!SMTT("r10") DEF IvP_Uniq, IvP_Ex
  <2>3. IvP_Pre'
    BY <2>1, <1>15, IvTP!SMTT("r10") DEF IvP_Pre
  <2>4. IvP_Post'
    BY <2>1, <1>15, <1>8, IvTP!SMTT("r10") DEF IvInv, IvPairInv, IvP_Post
  <2> QED BY <2>2, <2>3, <2>4, IvTP!SMTT("r10") DEF IvPairInv
<1>17. \A u \in Writers : IvWInv(u)'
  BY <1>14, <1>15, IvTP!SMTT("r10")
<1> QED BY <1>10, <1>11, <1>12, <1>13, <1>17, <1>16, IvTP!SMTT("r10") DEF IvInv
LEMMA IvStepCommitB1 ==
  ASSUME IvInv, NEW w \in Writers, CommitSnapshot(w), wManifest[w].id + 1 \notin DOMAIN manifest,
         wManifest[w].id + 1 > LastManifestId
  PROVE IvInv'
<1>0. IvCommitX(w)
  BY IvCommitXL
<1> DEFINE st == wState[w]  ep == wEpoch[w]  man == wManifest[w]  ld == wManifestLoad[w]
           nx == wNextWalId[w]  md == wMachineData[w]  rid == wReplayId[w]
           st2 == wState'[w]  ep2 == wEpoch'[w]  man2 == wManifest'[w]  ld2 == wManifestLoad'[w]
           nx2 == wNextWalId'[w]  md2 == wMachineData'[w]  rid2 == wReplayId'[w]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
           hist == auxWrittenEntries
           nman == [man EXCEPT !.id = man.id + 1, !.replayAfterWalId = nx - 1 + 1]


<1>2. /\ IvW_NilS(st, man, ld)
      /\ IvW_ManS(man, lm, lw)
      /\ IvW_ChkS(ld)
      /\ IvW_ResetS(st, ld)
      /\ IvW_NPosS(nx)
      /\ IvW_EpS(st, ep, man, lm)
      /\ IvW_EpEqS(st, ep, man)
      /\ IvW_EpValS(st, ep, man, ld)
      /\ IvW_CBS(st, man, lm, bmid)
      /\ IvW_FenS(st, ep, lm)
      /\ IvW_NxAS(st, nx, lw)
      /\ IvW_NxBS(st, nx, lw)
      /\ IvW_ClaimS(st, man, nx)
      /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wal)
      /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist)
      /\ IvW_NFS(st, man, ep, ld, lm)
      /\ IvO_ManS(st, man, ep, lm)
      /\ IvO_RepS(st, man, ep, nx, lm)
      /\ IvO_FrontS(st, man, ep, nx, lm, lw)
      /\ IvO_ValidS(st, man, ep, ld, lm)
      /\ IvO_NFS(st, man, ep, lm)
      /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
      /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
      /\ IvW_NotNFS(st)
  BY IvWOld, IvTP!SMTT("r10") DEF IvWInvS
<1>3. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin WALObjectType /\ NIL \notin Seq(Values)
      /\ bmid \in Nat /\ bmid < lm.id /\ lm.replayAfterWalId >= 1 /\ lm.replayAfterWalId <= lw + 1 /\ lw \in Nat
      /\ ld \in [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]
      /\ man \in ManifestType \cup {NIL} /\ ep \in Nat /\ nx \in Nat /\ md \in Seq(Values) /\ rid \in Nat
      /\ hist \in Seq(HistoryEntryType)
      /\ man \in ManifestType /\ man # NIL
      /\ st = COMMIT_SNAPSHOT
      /\ man.id >= 1 /\ man.id <= lm.id /\ (man.id = lm.id => man = lm)
      /\ man.writerEpoch = ep
      /\ nx >= 1
  BY SentinelDomain, IvFacts, IvWType, IvCodesLem, <1>0, <1>2, IvTP!SMTT("r10") DEF BoundaryType, IvCodes, IvCommitX, IvW_ManS, IvW_NilS, IvW_EpEqS, IvW_NPosS, IvActive, IvValidate, ManifestType, IvCommitX
<1>19. /\ \A k \in DOMAIN manifest : k \in Nat /\ manifest[k] \in ManifestType
       /\ (LastManifestId = 0 /\ lm.id = 1) \/ (LastManifestId >= 2 /\ lm.id = LastManifestId)
       /\ \A k \in DOMAIN manifest : k <= LastManifestId
       /\ LastManifestId \in Nat
       /\ \A i \in 1..Len(hist) : 1 <= hist[i].walId /\ hist[i].walId <= lw
       /\ \A k \in DOMAIN snapshot : k \in Nat /\ snapshot[k] \in Seq(Values)
  BY IvFacts, IvTP!SMTT("r10") DEF IvInv, TypeOK, IvWalInv, IvL_HRange
<1>4. man = lm
  BY <1>3, <1>19, IvTP!SMTT("r10") DEF ManifestType
<1>11. /\ IvOwnS(st, man, ep, lm)
       /\ nx = lw + 1
       /\ nx - 1 \in DOMAIN snapshot /\ snapshot[nx - 1] = md
       /\ IvHPh(md, nx, hist)
  <2>1. IvOwnS(st, man, ep, lm)
    BY <1>3, <1>4, IvCodesLem, IvTP!SMTT("r10") DEF IvOwnS, IvActive, IvCodes
  <2> QED BY <2>1, <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_FrontS, IvO_CommitS, IvW_HistS, IvPost, IvNextS, IvCodes
<1>5. /\ IvExtF(manifest, man.id + 1, nman, manifest')
      /\ wState' = [wState EXCEPT ![w] = READY] /\ wManifest' = [wManifest EXCEPT ![w] = nman]
      /\ UNCHANGED <<boundary, wal, snapshot, gcType, gcState, gcLastWalId, gcBoundary, gcManifest,
                     auxUsedValues, auxWrittenEntries, wEpoch, wManifestLoad, wNextWalId, wMachineData, wReplayId>>
  BY <1>0, IvTP!SMTT("r10") DEF IvCommitX, gcVars, auxVars
<1>6. /\ nman \in ManifestType /\ nman # NIL /\ nman.id = lm.id + 1 /\ nman.writerEpoch = lm.writerEpoch
      /\ nman.replayAfterWalId = nx /\ man.id + 1 \in Nat /\ man.id + 1 >= 2 /\ nman.writerEpoch = ep
  BY <1>3, <1>4, IvTP!SMTT("r10") DEF ManifestType
<1>7. ReadLastManifest' = nman /\ LastManifestId' = man.id + 1
  BY <1>5, <1>6, IvLMExt, IvTP!SMTT("r10")
<1>8. LastWalId' = lw
  BY <1>5, IvTP!SMTT("r10") DEF LastWalId
<1>9. /\ st2 = READY /\ man2 = nman /\ ep2 = ep /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
      /\ \A u \in Writers \ {w} : IvSame(u)
  BY <1>5, IvTP!SMTT("r10") DEF IvInv, TypeOK, IvSame
<1>10. TypeOK'
  BY <1>5, <1>6, IvTP!SMTT("r10") DEF IvInv, TypeOK, IvExtF
<1>12. IvManInv'
  BY <1>3, <1>19, <1>4, <1>5, <1>6, <1>7, <1>11, IvTP!SMTT("r10") DEF IvInv, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep,
     IvExtF, ManifestType
<1>13. IvWalInv'
  <2>1. IvL_Max' /\ IvL_HRange' /\ IvL_HInc' /\ IvL_DH'
    BY <1>5, <1>8, IvTP!SMTT("r10") DEF IvInv, IvWalInv, IvL_Max, IvL_HRange, IvL_HInc, IvL_DH
  <2>2. IvL_Rep' /\ IvL_NH' /\ IvL_WH'
    BY <1>3, <1>19, <1>5, <1>6, <1>7, <1>8, <1>11, IvTP!SMTT("r10") DEF IvL_Rep, IvL_NH, IvL_WH, HistoryEntryType
  <2>3. IvL_Snap'
    BY <1>3, <1>19, <1>5, <1>6, <1>7, <1>11, IvTP!SMTT("r10") DEF IvL_Snap
  <2> QED BY <2>1, <2>2, <2>3, IvTP!SMTT("r10") DEF IvWalInv
<1>14. \A gc \in GarbageCollectors : IvGcInv(gc)'
  <2> SUFFICES ASSUME NEW gc \in GarbageCollectors PROVE IvGcInv(gc)'
    BY IvTP!SMTT("r10")
  <2>1. /\ IvG_TyS(gcState[gc], gcType[gc]) /\ IvG_ManS(gcState[gc], gcManifest[gc], lm)
        /\ IvG_BndS(gcState[gc], gcBoundary[gc], boundary) /\ IvG_AdvS(gcState[gc], gcBoundary[gc], gcManifest[gc])
        /\ IvG_DelS(gcState[gc], gcType[gc], gcBoundary[gc], boundary) /\ IvG_LwS(gcLastWalId[gc], lw)
        /\ IvGLocType(gcType[gc], gcState[gc], gcLastWalId[gc], gcBoundary[gc], gcManifest[gc])
    BY IvGOld, IvTP!SMTT("r10")
  <2>2. IvG_ManS(gcState[gc], gcManifest[gc], nman)
    BY <2>1, <1>3, <1>6, <1>11, IvTP!SMTT("r10") DEF IvG_ManS, IvGLocType, ManifestType
  <2> QED BY <2>1, <2>2, <1>5, <1>7, <1>8, IvTP!SMTT("r10") DEF IvGcInv, IvGcInvS
<1>15. IvWInv(w)'
  <2>1. IvWInvS(READY, ep, nman, ld, nx, md, rid, nman, lw, bmid, wal, snapshot, hist)

    <3>1. /\ IvW_ChkS(ld)
          /\ IvW_NPosS(nx)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_EpValS(READY, ep, nman, ld)
          /\ IvW_CBS(READY, nman, nman, bmid)
          /\ IvW_FenS(READY, ep, nman)
          /\ IvW_NxAS(READY, nx, lw)
          /\ IvW_NxBS(READY, nx, lw)
          /\ IvW_ClaimS(READY, nman, nx)
          /\ IvW_NFS(READY, nman, ep, ld, nman)
          /\ IvO_RepS(READY, nman, ep, nx, nman)
          /\ IvO_ValidS(READY, nman, ep, ld, nman)
          /\ IvO_NFS(READY, nman, ep, nman)
          /\ IvO_ReplayS(READY, nman, ep, nx, md, rid, nman, hist)
          /\ IvO_CommitS(READY, nman, ep, nx, md, nman, snapshot)
          /\ IvW_NotNFS(READY)
      BY IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_NFS, IvO_RepS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(READY, nman, ld)
      BY <1>2, <1>3, <1>4, <1>6, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ManS(nman, nman, lw)
      BY <1>2, <1>3, <1>4, <1>6, <1>11, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3>5. IvW_ResetS(READY, ld)
      BY <1>2, <1>3, <1>4, <1>6, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_EpS(READY, ep, nman, nman)
      BY <1>2, <1>3, <1>4, <1>6, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3>7. IvW_EpEqS(READY, ep, nman)
      BY <1>2, <1>3, <1>4, <1>6, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpEqS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3>8. IvW_FrontS(READY, nman, ep, ld, nx, nman, lw, wal)
      BY <1>2, <1>3, <1>6, <1>11, IvCodesLem, IvTP!SMTT("r10") DEF IvW_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>9. IvW_HistS(READY, nman, ep, ld, nx, md, nman, hist)
      BY <1>2, <1>3, <1>6, <1>11, IvCodesLem, IvTP!SMTT("r10") DEF IvW_HistS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>10. IvO_ManS(READY, nman, ep, nman)
      BY <1>2, <1>3, <1>4, <1>6, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>11. IvO_FrontS(READY, nman, ep, nx, nman, lw)
      BY <1>2, <1>3, <1>6, <1>11, IvCodesLem, IvTP!SMTT("r10") DEF IvO_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, <3>10, <3>11, IvTP!SMTT("r10") DEF IvWInvS
  <2> QED BY <2>1, <1>7, <1>8, <1>9, <1>5, IvTP!SMTT("r10") DEF IvWInv
<1>16. \A u \in Writers \ {w} : /\ IvWInv(u)'
                                /\ ~IvOwn(u)'
                                /\ IvLivePost(u)' => IvLivePost(u)
                                /\ IvLivePre(u)' => IvLivePre(u)
                                /\ ~IvOwn(u)
                                /\ IvNext(u)' = IvNext(u)
  <2> SUFFICES ASSUME NEW u \in Writers \ {w}
               PROVE /\ IvWInv(u)'
                     /\ ~IvOwn(u)'
                     /\ IvLivePost(u)' => IvLivePost(u)
                     /\ IvLivePre(u)' => IvLivePre(u)
                     /\ ~IvOwn(u)
                     /\ IvNext(u)' = IvNext(u)
    BY IvTP!SMTT("r10")
  <2>1. IvWInvS(wState[u], wEpoch[u], wManifest[u], wManifestLoad[u], wNextWalId[u],
                wMachineData[u], wReplayId[u], lm, lw, bmid, wal, snapshot, hist)
    BY IvWOld, IvTP!SMTT("r10")
  <2>2. wManifest[u] \in ManifestType \cup {NIL} /\ wEpoch[u] \in Nat
    BY IvWType, IvTP!SMTT("r10")
  <2>8. ~IvOwnS(wState[u], wManifest[u], wEpoch[u], lm)
    <3>1. IvOwnS(st, man, ep, lm) /\ w \in Writers /\ u \in Writers /\ u # w
      BY <1>11, IvTP!SMTT("r10")
    <3> QED BY <3>1, IvTP!SMTT("r10") DEF IvInv, IvPairInv, IvP_Uniq, IvOwn
  <2>3. /\ ~IvOwnS(wState[u], wManifest[u], wEpoch[u], nman)
        /\ wManifest[u] # nman
    BY <2>1, <2>2, <2>8, <1>3, <1>6, IvTP!SMTT("r10") DEF IvWInvS, IvW_ManS, IvOwnS, ManifestType
  <2>7. /\ lm \in ManifestType /\ nman \in ManifestType /\ NIL \notin ManifestType
        /\ nman.id = lm.id + 1 /\ nman.writerEpoch >= lm.writerEpoch
        /\ (wState[u] = CHECK_BOUNDARY /\ wManifest[u] = lm) => nman.writerEpoch > lm.writerEpoch
    BY <1>3, <1>6, <2>8, IvTP!SMTT("r10") DEF ManifestType, IvOwnS
  <2>4. IvWInvS(wState[u], wEpoch[u], wManifest[u], wManifestLoad[u], wNextWalId[u],
                wMachineData[u], wReplayId[u], nman, lw, bmid, wal, snapshot, hist)
    BY <2>1, <2>2, <2>3, <2>7, IvOtherLmS, IvTP!Zenon
  <2>5. /\ IvLivePostS(wState[u], wManifest[u], wEpoch[u], wManifestLoad[u], nman)
             => IvLivePostS(wState[u], wManifest[u], wEpoch[u], wManifestLoad[u], lm)
        /\ IvLivePreS(wState[u], wManifest[u], wEpoch[u], wManifestLoad[u], nman, bmid)
             => IvLivePreS(wState[u], wManifest[u], wEpoch[u], wManifestLoad[u], lm, bmid)
    BY <2>3, IvLiveLm, IvTP!SMTT("r10")
  <2>6. IvSame(u)
    BY <1>9, IvTP!SMTT("r10")
  <2> QED BY <2>3, <2>4, <2>5, <2>6, <2>8, <1>5, <1>7, <1>8, IvTP!SMTT("r10")
     DEF IvWInv, IvSame, IvOwn, IvLivePost, IvLivePre, IvNext
<1>17. IvPairInv'
  <2>1. /\ IvOwn(w)' /\ IvOwn(w) /\ IvLivePost(w)' /\ IvLivePost(w) /\ IvNext(w)' = IvNext(w)
        /\ wState'[w] \in IvPost /\ wState[w] \in IvPost
    BY <1>3, <1>6, <1>7, <1>9, <1>11, IvCodesLem, IvTP!SMTT("r10") DEF IvOwn, IvOwnS, IvActive, IvLivePost, IvLivePostS,
       IvPost, IvNext, IvNextS, IvCodes
  <2>2. IvP_Uniq' /\ IvP_Ex'
    BY <2>1, <1>16, IvTP!SMTT("r10") DEF IvP_Uniq, IvP_Ex
  <2>3. IvP_Pre'
    <3> SUFFICES ASSUME NEW u \in Writers, NEW o \in Writers,
                        IvLivePre(u)', ~IvOwn(u)', IvOwn(o)', wState'[o] \in IvPost
                 PROVE IvNext(u)' <= LastWalId'
      BY IvTP!SMTT("r10") DEF IvP_Pre
    <3>1. o = w /\ u # w
      BY <2>1, <1>16, IvTP!SMTT("r10")
    <3> QED BY <3>1, <2>1, <1>16, <1>8, IvTP!SMTT("r10") DEF IvInv, IvPairInv, IvP_Pre
  <2>4. IvP_Post'
    BY <2>1, <1>16, <1>8, IvTP!SMTT("r10") DEF IvInv, IvPairInv, IvP_Post
  <2> QED BY <2>2, <2>3, <2>4, IvTP!SMTT("r10") DEF IvPairInv
<1>18. \A u \in Writers : IvWInv(u)'
  BY <1>15, <1>16, IvTP!SMTT("r10")
<1> QED BY <1>10, <1>12, <1>13, <1>14, <1>18, <1>17, IvTP!SMTT("r10") DEF IvInv
LEMMA IvStepWriteFenceB ==
  ASSUME IvInv, NEW w \in Writers, WriteFenceWalEntry(w), wNextWalId[w] \notin DOMAIN wal
  PROVE IvInv'
<1>0. IvWriteFenceX(w)
  BY IvWriteFenceXL
<1> DEFINE st == wState[w]  ep == wEpoch[w]  man == wManifest[w]  ld == wManifestLoad[w]
           nx == wNextWalId[w]  md == wMachineData[w]  rid == wReplayId[w]
           st2 == wState'[w]  ep2 == wEpoch'[w]  man2 == wManifest'[w]  ld2 == wManifestLoad'[w]
           nx2 == wNextWalId'[w]  md2 == wMachineData'[w]  rid2 == wReplayId'[w]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
           hist == auxWrittenEntries
           fe == [kind |-> FENCE, epoch |-> ep]
           lw2 == LastWalId'


<1>2. /\ IvW_NilS(st, man, ld)
      /\ IvW_ManS(man, lm, lw)
      /\ IvW_ChkS(ld)
      /\ IvW_ResetS(st, ld)
      /\ IvW_NPosS(nx)
      /\ IvW_EpS(st, ep, man, lm)
      /\ IvW_EpEqS(st, ep, man)
      /\ IvW_EpValS(st, ep, man, ld)
      /\ IvW_CBS(st, man, lm, bmid)
      /\ IvW_FenS(st, ep, lm)
      /\ IvW_NxAS(st, nx, lw)
      /\ IvW_NxBS(st, nx, lw)
      /\ IvW_ClaimS(st, man, nx)
      /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wal)
      /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist)
      /\ IvW_NFS(st, man, ep, ld, lm)
      /\ IvO_ManS(st, man, ep, lm)
      /\ IvO_RepS(st, man, ep, nx, lm)
      /\ IvO_FrontS(st, man, ep, nx, lm, lw)
      /\ IvO_ValidS(st, man, ep, ld, lm)
      /\ IvO_NFS(st, man, ep, lm)
      /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
      /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
      /\ IvW_NotNFS(st)
  BY IvWOld, IvTP!SMTT("r10") DEF IvWInvS
<1>3. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin WALObjectType /\ NIL \notin Seq(Values)
      /\ bmid \in Nat /\ bmid < lm.id /\ lm.replayAfterWalId >= 1 /\ lm.replayAfterWalId <= lw + 1 /\ lw \in Nat
      /\ ld \in [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]
      /\ man \in ManifestType \cup {NIL} /\ ep \in Nat /\ nx \in Nat /\ md \in Seq(Values) /\ rid \in Nat
      /\ hist \in Seq(HistoryEntryType)
      /\ man \in ManifestType /\ man # NIL
      /\ st = WRITE_FENCE
      /\ nx >= 1 /\ nx <= lw + 1
      /\ ld = IvResetLoad /\ man.writerEpoch = ep
      /\ IvOwnS(st, man, ep, lm) => lm.replayAfterWalId <= nx
  BY SentinelDomain, IvFacts, IvWType, IvCodesLem, <1>0, <1>2, IvTP!SMTT("r10") DEF BoundaryType, IvCodes, IvWriteFenceX, IvW_NPosS, IvW_NxAS, IvW_ResetS, IvW_EpEqS, IvO_RepS, IvActive, IvValidate, IvPreSt, IvWriteFenceX
<1>19. /\ \A i \in DOMAIN wal : i <= lw
       /\ DOMAIN wal \subseteq Nat
       /\ (DOMAIN wal # {} => lw \in DOMAIN wal)
       /\ (DOMAIN wal = {} => lw = 0)
       /\ \A i \in 1..Len(hist) : hist[i].walId \in Nat
       /\ \A i \in lm.replayAfterWalId..lw : i \in DOMAIN wal
       /\ \A i \in DOMAIN wal : wal[i] \in WALObjectType
       /\ \A i \in 1..Len(hist) : 1 <= hist[i].walId /\ hist[i].walId <= lw
       /\ IvL_HInc /\ IvL_DH /\ IvL_WH /\ IvL_Snap
       /\ auxUsedValues \subseteq Values
  BY IvFacts, IvTP!SMTT("r10") DEF IvInv, TypeOK, IvWalInv, IvL_HRange, LastWalId, HistoryEntryType
<1>4. IvOwnS(st, man, ep, lm) => nx = lw + 1
  BY <1>3, <1>19, IvTP!SMTT("r10") DEF ManifestType
<1>5. /\ IvExtF(wal, nx, fe, wal')
      /\ wState' = [wState EXCEPT ![w] = VALIDATE_BEFORE_REPLAY]
      /\ UNCHANGED <<manifest, snapshot, boundary, gcType, gcState, gcLastWalId, gcBoundary, gcManifest,
                     auxUsedValues, auxWrittenEntries, wEpoch, wManifest, wManifestLoad, wNextWalId, wMachineData, wReplayId>>
  BY <1>0, IvTP!SMTT("r10") DEF IvWriteFenceX, gcVars, auxVars
<1>6. /\ lw2 \in Nat /\ lw <= lw2
      /\ \/ nx = lw + 1 /\ lw2 = lw + 1
         \/ nx <= lw /\ lw2 = lw
  BY <1>3, <1>5, IvLWExt, IvTP!SMTT("r10")
<1>7. ReadLastManifest' = lm /\ LastManifestId' = LastManifestId
  BY <1>5, IvTP!SMTT("r10") DEF ReadLastManifest, LastManifestId
<1>8. nx = lw + 1 => \A u \in Writers \ {w} : ~(IvOwn(u) /\ wState[u] \in IvPost)
  <2> SUFFICES ASSUME nx = lw + 1, NEW u \in Writers \ {w}, IvOwn(u), wState[u] \in IvPost PROVE FALSE
    BY IvTP!SMTT("r10")
  <2>1. ~IvOwn(w)
    BY IvTP!SMTT("r10") DEF IvInv, IvPairInv, IvP_Uniq
  <2>2. IvLivePre(w) /\ IvNext(w) = nx
    BY <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvLivePre, IvLivePreS, IvNext, IvNextS, IvCodes
  <2> QED BY <2>1, <2>2, <1>3, IvTP!SMTT("r10") DEF IvInv, IvPairInv, IvP_Pre
<1>9. /\ st2 = VALIDATE_BEFORE_REPLAY /\ man2 = man /\ ep2 = ep /\ ld2 = ld /\ nx2 = nx /\ md2 = md /\ rid2 = rid
      /\ \A u \in Writers \ {w} : IvSame(u)
  BY <1>5, IvTP!SMTT("r10") DEF IvInv, TypeOK, IvSame
<1>10. TypeOK'
  BY <1>3, <1>5, IvTP!SMTT("r10") DEF IvInv, TypeOK, IvExtF, WALObjectType, FenceObjectType
<1>11. IvManInv'
  BY <1>5, <1>7, IvTP!SMTT("r10") DEF IvInv, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep
<1>12. IvWalInv'
  <2>1. IvL_Max'
    BY <1>3, <1>5, <1>6, <1>19, IvTP!SMTT("r10") DEF IvL_Max, IvExtF
  <2>7. IvL_Rep' /\ IvL_NH'
    BY <1>3, <1>5, <1>6, <1>7, <1>19, IvTP!SMTT("r10") DEF IvL_Rep, IvL_NH, IvExtF, ManifestType
  <2>8. auxWrittenEntries' = auxWrittenEntries
    BY <1>5, IvTP!SMTT("r10")
  <2>9. IvL_HInc'
    BY <2>8, <1>19, IvTP!SMTT("r10") DEF IvL_HInc
  <2>10. IvL_HRange'
    BY <2>8, <1>3, <1>6, <1>19, IvTP!SMTT("r10") DEF IvL_HRange
  <2>2. IvL_HRange' /\ IvL_HInc'
    BY <2>9, <2>10, IvTP!SMTT("r10")
  <2>3. IvL_DH'
    BY <1>5, <1>19, IvCodesLem, IvTP!SMTT("r10") DEF IvL_DH, IvExtF, IvCodes
  <2>4. IvL_WH' /\ IvL_Snap'
    BY <1>5, <1>7, <1>19, IvTP!SMTT("r10") DEF IvL_WH, IvL_Snap, IvExtF
  <2> QED BY <2>1, <2>7, <2>2, <2>3, <2>4, IvTP!SMTT("r10") DEF IvWalInv
<1>13. \A gc \in GarbageCollectors : IvGcInv(gc)'
  <2> SUFFICES ASSUME NEW gc \in GarbageCollectors PROVE IvGcInv(gc)'
    BY IvTP!SMTT("r10")
  <2>1. /\ IvG_TyS(gcState[gc], gcType[gc]) /\ IvG_ManS(gcState[gc], gcManifest[gc], lm)
        /\ IvG_BndS(gcState[gc], gcBoundary[gc], boundary) /\ IvG_AdvS(gcState[gc], gcBoundary[gc], gcManifest[gc])
        /\ IvG_DelS(gcState[gc], gcType[gc], gcBoundary[gc], boundary) /\ IvG_LwS(gcLastWalId[gc], lw)
        /\ IvGLocType(gcType[gc], gcState[gc], gcLastWalId[gc], gcBoundary[gc], gcManifest[gc])
    BY IvGOld, IvTP!SMTT("r10")
  <2>2. IvG_LwS(gcLastWalId[gc], lw2)
    BY <2>1, <1>3, <1>6, IvTP!SMTT("r10") DEF IvG_LwS, IvGLocType
  <2> QED BY <2>1, <2>2, <1>5, <1>7, IvTP!SMTT("r10") DEF IvGcInv, IvGcInvS
<1>14. IvWInv(w)'
  <2>1. IvWInvS(VALIDATE_BEFORE_REPLAY, ep, man, ld, nx, md, rid, lm, lw2, bmid, wal', snapshot, hist)

    <3>1. /\ IvW_ChkS(ld)
          /\ IvW_NPosS(nx)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_ResetS(VALIDATE_BEFORE_REPLAY, ld)
          /\ IvW_EpEqS(VALIDATE_BEFORE_REPLAY, ep, man)
          /\ IvW_CBS(VALIDATE_BEFORE_REPLAY, man, lm, bmid)
          /\ IvW_FenS(VALIDATE_BEFORE_REPLAY, ep, lm)
          /\ IvW_NxAS(VALIDATE_BEFORE_REPLAY, nx, lw2)
          /\ IvW_NxBS(VALIDATE_BEFORE_REPLAY, nx, lw2)
          /\ IvW_ClaimS(VALIDATE_BEFORE_REPLAY, man, nx)
          /\ IvW_HistS(VALIDATE_BEFORE_REPLAY, man, ep, ld, nx, md, lm, hist)
          /\ IvW_NFS(VALIDATE_BEFORE_REPLAY, man, ep, ld, lm)
          /\ IvO_NFS(VALIDATE_BEFORE_REPLAY, man, ep, lm)
          /\ IvO_ReplayS(VALIDATE_BEFORE_REPLAY, man, ep, nx, md, rid, lm, hist)
          /\ IvO_CommitS(VALIDATE_BEFORE_REPLAY, man, ep, nx, md, lm, snapshot)
          /\ IvW_NotNFS(VALIDATE_BEFORE_REPLAY)
      BY IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvW_EpEqS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_HistS, IvW_NFS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(VALIDATE_BEFORE_REPLAY, man, ld)
      BY <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ManS(man, lm, lw2)
      BY <1>2, <1>3, <1>4, <1>6, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3>5. IvW_EpS(VALIDATE_BEFORE_REPLAY, ep, man, lm)
      BY <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_EpValS(VALIDATE_BEFORE_REPLAY, ep, man, ld)
      BY <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpValS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>7. IvW_FrontS(VALIDATE_BEFORE_REPLAY, man, ep, ld, nx, lm, lw2, wal')
      BY <1>2, <1>3, <1>4, <1>6, IvCodesLem, IvTP!SMTT("r10") DEF IvW_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>8. IvO_ManS(VALIDATE_BEFORE_REPLAY, man, ep, lm)
      BY <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>9. IvO_RepS(VALIDATE_BEFORE_REPLAY, man, ep, nx, lm)
      BY <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_RepS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>10. IvO_FrontS(VALIDATE_BEFORE_REPLAY, man, ep, nx, lm, lw2)
      BY <1>2, <1>3, <1>4, <1>6, IvCodesLem, IvTP!SMTT("r10") DEF IvO_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>11. IvO_ValidS(VALIDATE_BEFORE_REPLAY, man, ep, ld, lm)
      BY <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ValidS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, <3>10, <3>11, IvTP!SMTT("r10") DEF IvWInvS
  <2> QED BY <2>1, <1>7, <1>9, <1>5, IvTP!SMTT("r10") DEF IvWInv
<1>15. \A u \in Writers \ {w} : IvWInv(u)'
  <2> SUFFICES ASSUME NEW u \in Writers \ {w} PROVE IvWInv(u)'
    BY IvTP!SMTT("r10")
  <2>1. IvWInvS(wState[u], wEpoch[u], wManifest[u], wManifestLoad[u], wNextWalId[u],
                wMachineData[u], wReplayId[u], lm, lw, bmid, wal, snapshot, hist)
    BY IvWOld, IvTP!SMTT("r10")
  <2>2. /\ lw \in Nat /\ wNextWalId[u] \in Nat /\ wManifest[u] \in ManifestType \cup {NIL} /\ nx \in Nat
        /\ nx \notin DOMAIN wal /\ IvExtF(wal, nx, fe, wal') /\ fe.kind = FENCE
        /\ lw2 = lw \/ (lw2 = lw + 1 /\ nx = lw + 1)
        /\ lw2 = lw + 1 => ~(IvOwnS(wState[u], wManifest[u], wEpoch[u], lm) /\ wState[u] \in IvPost)
    BY <1>3, <1>5, <1>6, <1>8, IvWType, IvTP!SMTT("r10") DEF IvOwn
  <2>3. IvWInvS(wState[u], wEpoch[u], wManifest[u], wManifestLoad[u], wNextWalId[u],
                wMachineData[u], wReplayId[u], lm, lw2, bmid, wal', snapshot, hist)
    BY <2>1, <2>2, IvOtherFenceS, IvTP!Zenon
  <2>4. IvSame(u)
    BY <1>9, IvTP!SMTT("r10")
  <2> QED BY <2>3, <2>4, <1>5, <1>7, IvTP!SMTT("r10") DEF IvWInv, IvSame
<1>16. IvPairInv'
  <2>1. \A x \in Writers : IvOwn(x)' <=> IvOwn(x)
    BY <1>3, <1>7, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvOwn, IvOwnS, IvActive, IvSame, IvCodes
  <2>2. \A u \in Writers \ {w} : /\ (IvLivePre(u)' <=> IvLivePre(u)) /\ (IvLivePost(u)' <=> IvLivePost(u))
                                 /\ IvNext(u)' = IvNext(u) /\ wState'[u] = wState[u]
    BY <1>5, <1>7, <1>9, IvTP!SMTT("r10") DEF IvLivePre, IvLivePost, IvNext, IvSame
  <2>3. /\ ~IvLivePre(w)' /\ (IvLivePost(w)' <=> IvOwn(w)) /\ IvNext(w)' = nx + 1 /\ wState'[w] \in IvPost
    BY <1>3, <1>5, <1>7, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvLivePre, IvLivePreS, IvLivePost, IvLivePostS,
       IvOwn, IvOwnS, IvActive, IvNext, IvNextS, IvPost, IvCodes
  <2>4. IvP_Uniq' /\ IvP_Ex'
    BY <2>1, <1>7, IvTP!SMTT("r10") DEF IvInv, IvPairInv, IvP_Uniq, IvP_Ex
  <2>5. IvP_Pre'
    <3> SUFFICES ASSUME NEW u \in Writers, NEW o \in Writers,
                        IvLivePre(u)', ~IvOwn(u)', IvOwn(o)', wState'[o] \in IvPost
                 PROVE IvNext(u)' <= LastWalId'
      BY IvTP!SMTT("r10") DEF IvP_Pre
    <3>1. u # w
      BY <2>3, IvTP!SMTT("r10")
    <3>2. CASE o # w
      BY <3>1, <3>2, <2>1, <2>2, <1>3, <1>6, IvFacts, IvTP!SMTT("r10") DEF IvInv, IvPairInv, IvP_Pre
    <3>3. CASE o = w
      <4>1. IvOwn(w) /\ nx = lw + 1 /\ lw2 = lw + 1
        BY <3>3, <2>1, <1>4, <1>6, IvTP!SMTT("r10") DEF IvOwn
      <4>2. IvLivePre(u) => IvNext(u) <= lw + 1
        BY IvLiveNextW, IvTP!SMTT("r10")
      <4> QED BY <3>1, <4>1, <4>2, <2>2, IvTP!SMTT("r10")
    <3> QED BY <3>2, <3>3, IvTP!SMTT("r10")
  <2>6. IvP_Post'
    <3> SUFFICES ASSUME NEW w1 \in Writers, NEW w2 \in Writers,
                        IvLivePost(w1)', IvLivePost(w2)',
                        IvNext(w1)' = LastWalId' + 1, IvNext(w2)' = LastWalId' + 1
                 PROVE w1 = w2
      BY IvTP!SMTT("r10") DEF IvP_Post
    <3>1. \A u \in Writers \ {w} : IvLivePost(u) => IvNext(u) <= lw + 1
      BY IvLiveNextW, IvTP!SMTT("r10")
    <3>2. IvOwn(w) => lw2 = lw + 1
      BY <1>4, <1>6, IvTP!SMTT("r10") DEF IvOwn
    <3>3. \A u \in Writers : IvNext(u) \in Nat
      BY IvFacts, IvTP!SMTT("r10")
    <3> QED BY <3>1, <3>2, <3>3, <2>2, <2>3, <1>6, IvTP!SMTT("r10") DEF IvInv, IvPairInv, IvP_Post
  <2> QED BY <2>4, <2>5, <2>6, IvTP!SMTT("r10") DEF IvPairInv
<1>17. \A u \in Writers : IvWInv(u)'
  BY <1>14, <1>15, IvTP!SMTT("r10")
<1> QED BY <1>10, <1>11, <1>12, <1>13, <1>17, <1>16, IvTP!SMTT("r10") DEF IvInv
LEMMA IvStepAppendB ==
  ASSUME IvInv, NEW w \in Writers, NEW v \in Values, AppendEntryToWAL(w, v), wNextWalId[w] \notin DOMAIN wal
  PROVE IvInv'
<1>0. IvAppendX(w, v)
  BY IvAppendXL
<1> DEFINE st == wState[w]  ep == wEpoch[w]  man == wManifest[w]  ld == wManifestLoad[w]
           nx == wNextWalId[w]  md == wMachineData[w]  rid == wReplayId[w]
           st2 == wState'[w]  ep2 == wEpoch'[w]  man2 == wManifest'[w]  ld2 == wManifestLoad'[w]
           nx2 == wNextWalId'[w]  md2 == wMachineData'[w]  rid2 == wReplayId'[w]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
           hist == auxWrittenEntries
           de == [kind |-> DATA, epoch |-> ep, value |-> v]
           he == [walId |-> nx, value |-> v]


<1>2. /\ IvW_NilS(st, man, ld)
      /\ IvW_ManS(man, lm, lw)
      /\ IvW_ChkS(ld)
      /\ IvW_ResetS(st, ld)
      /\ IvW_NPosS(nx)
      /\ IvW_EpS(st, ep, man, lm)
      /\ IvW_EpEqS(st, ep, man)
      /\ IvW_EpValS(st, ep, man, ld)
      /\ IvW_CBS(st, man, lm, bmid)
      /\ IvW_FenS(st, ep, lm)
      /\ IvW_NxAS(st, nx, lw)
      /\ IvW_NxBS(st, nx, lw)
      /\ IvW_ClaimS(st, man, nx)
      /\ IvW_FrontS(st, man, ep, ld, nx, lm, lw, wal)
      /\ IvW_HistS(st, man, ep, ld, nx, md, lm, hist)
      /\ IvW_NFS(st, man, ep, ld, lm)
      /\ IvO_ManS(st, man, ep, lm)
      /\ IvO_RepS(st, man, ep, nx, lm)
      /\ IvO_FrontS(st, man, ep, nx, lm, lw)
      /\ IvO_ValidS(st, man, ep, ld, lm)
      /\ IvO_NFS(st, man, ep, lm)
      /\ IvO_ReplayS(st, man, ep, nx, md, rid, lm, hist)
      /\ IvO_CommitS(st, man, ep, nx, md, lm, snapshot)
      /\ IvW_NotNFS(st)
  BY IvWOld, IvTP!SMTT("r10") DEF IvWInvS
<1>3. /\ lm \in ManifestType /\ NIL \notin ManifestType /\ NIL \notin WALObjectType /\ NIL \notin Seq(Values)
      /\ bmid \in Nat /\ bmid < lm.id /\ lm.replayAfterWalId >= 1 /\ lm.replayAfterWalId <= lw + 1 /\ lw \in Nat
      /\ ld \in [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]
      /\ man \in ManifestType \cup {NIL} /\ ep \in Nat /\ nx \in Nat /\ md \in Seq(Values) /\ rid \in Nat
      /\ hist \in Seq(HistoryEntryType)
      /\ man \in ManifestType /\ man # NIL
      /\ st = READY
      /\ nx >= 1
      /\ ld = IvResetLoad
      /\ v \notin auxUsedValues
  BY SentinelDomain, IvFacts, IvWType, IvCodesLem, <1>0, <1>2, IvTP!SMTT("r10") DEF BoundaryType, IvCodes, IvAppendX, IvW_NPosS, IvW_ResetS, IvValidate, IvAppendX
<1>19. /\ \A i \in DOMAIN wal : i <= lw
       /\ DOMAIN wal \subseteq Nat
       /\ (DOMAIN wal # {} => lw \in DOMAIN wal)
       /\ (DOMAIN wal = {} => lw = 0)
       /\ \A i \in 1..Len(hist) : hist[i].walId \in Nat
       /\ \A i \in lm.replayAfterWalId..lw : i \in DOMAIN wal
       /\ \A i \in DOMAIN wal : wal[i] \in WALObjectType
       /\ \A i \in 1..Len(hist) : 1 <= hist[i].walId /\ hist[i].walId <= lw
       /\ IvL_HInc /\ IvL_DH /\ IvL_WH /\ IvL_Snap
       /\ auxUsedValues \subseteq Values
  BY IvFacts, IvTP!SMTT("r10") DEF IvInv, TypeOK, IvWalInv, IvL_HRange, LastWalId, HistoryEntryType
<1>4. nx = lw + 1
  BY <1>2, <1>3, <1>19, IvCodesLem, IvTP!SMTT("r10") DEF IvW_FrontS, IvLivePostS, IvNextS, IvCodes
<1>5. /\ IvExtF(wal, nx, de, wal')
      /\ wNextWalId' = [wNextWalId EXCEPT ![w] = nx + 1]
      /\ wMachineData' = [wMachineData EXCEPT ![w] = Append(md, v)]
      /\ auxUsedValues' = auxUsedValues \union {v}
      /\ auxWrittenEntries' = Append(hist, he)
      /\ UNCHANGED <<manifest, snapshot, boundary, gcType, gcState, gcLastWalId, gcBoundary, gcManifest,
                     wState, wEpoch, wManifest, wManifestLoad, wReplayId>>
  BY <1>0, <1>3, IvTP!SMTT("r10") DEF IvAppendX, gcVars, IvInv, TypeOK
<1>6. LastWalId' = lw + 1 /\ IvExtF(wal, lw + 1, de, wal') /\ lw + 1 \notin DOMAIN wal
  BY <1>3, <1>4, <1>5, IvLWExt, IvTP!SMTT("r10")
<1>7. ReadLastManifest' = lm /\ LastManifestId' = LastManifestId
  BY <1>5, IvTP!SMTT("r10") DEF ReadLastManifest, LastManifestId
<1>8. \A u \in Writers \ {w} : /\ ~(IvLivePost(u) /\ IvNext(u) = lw + 1)
                               /\ ~(IvOwn(u) /\ wState[u] \in IvPost)
  <2> SUFFICES ASSUME NEW u \in Writers \ {w}
               PROVE /\ ~(IvLivePost(u) /\ IvNext(u) = lw + 1)
                     /\ ~(IvOwn(u) /\ wState[u] \in IvPost)
    BY IvTP!SMTT("r10")
  <2>1. IvLivePost(w) /\ IvNext(w) = lw + 1
    BY <1>3, <1>4, IvCodesLem, IvTP!SMTT("r10") DEF IvLivePost, IvLivePostS, IvNext, IvNextS, IvCodes
  <2>2. ~(IvLivePost(u) /\ IvNext(u) = lw + 1)
    BY <2>1, IvTP!SMTT("r10") DEF IvInv, IvPairInv, IvP_Post
  <2>3. IvOwn(u) /\ wState[u] \in IvPost => IvLivePost(u) /\ IvNext(u) = lw + 1
    BY IvOwnPostLiveW, IvTP!SMTT("r10")
  <2> QED BY <2>2, <2>3, IvTP!SMTT("r10")
<1>20. /\ wNextWalId \in [Writers -> Nat] /\ wMachineData \in [Writers -> MachineDataType]
       /\ wState \in [Writers -> {IDLE, FIND_NEXT_WAL_ID, CLAIM_EPOCH, CHECK_BOUNDARY, WRITE_FENCE,
                               VALIDATE_BEFORE_RETRY, VALIDATE_BEFORE_REPLAY, VALIDATE_BEFORE_NOT_FOUND,
                               LOAD_SNAPSHOT, REPLAY_WAL, VALIDATE_AFTER_REPLAY, READY, COMMIT_SNAPSHOT, FENCED, NOT_FOUND}]
  BY IvTP!SMTT("r10") DEF IvInv, TypeOK
<1>21. /\ st2 = READY /\ man2 = man /\ ep2 = ep /\ ld2 = ld /\ nx2 = nx + 1 /\ md2 = Append(md, v) /\ rid2 = rid
  BY <1>3, <1>5, <1>20, IvTP!SMTT("r10")
<1>22. \A u \in Writers \ {w} : IvSame(u)
  BY <1>5, <1>20, IvTP!SMTT("r10") DEF IvSame
<1>9. /\ st2 = READY /\ man2 = man /\ ep2 = ep /\ ld2 = ld /\ nx2 = nx + 1 /\ md2 = Append(md, v) /\ rid2 = rid
      /\ \A u \in Writers \ {w} : IvSame(u)
  BY <1>21, <1>22, IvTP!SMTT("r10")
<1>10. TypeOK'
  BY <1>3, <1>5, <1>19, IvTP!SMTT("r10") DEF IvInv, TypeOK, IvExtF, WALObjectType, DataObjectType, HistoryEntryType, MachineDataType
<1>11. IvManInv'
  BY <1>5, <1>7, IvTP!SMTT("r10") DEF IvInv, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep
<1>12. IvWalInv'
  <2>1. IvL_Max' /\ IvL_Rep' /\ IvL_NH'
    BY <1>3, <1>4, <1>5, <1>6, <1>7, <1>19, IvTP!SMTT("r10") DEF IvL_Max, IvL_Rep, IvL_NH, IvExtF, ManifestType
  <2>8. auxWrittenEntries' = Append(hist, he) /\ he.walId = lw + 1 /\ lw + 1 >= 1
    BY <1>3, <1>4, <1>5, IvTP!SMTT("r10")
  <2>9. IvL_HInc'
    BY <2>8, <1>3, <1>19, IvTP!SMTT("r10") DEF IvL_HInc
  <2>10. IvL_HRange'
    BY <2>8, <1>3, <1>6, <1>19, IvTP!SMTT("r10") DEF IvL_HRange
  <2>2. IvL_HRange' /\ IvL_HInc'
    BY <2>9, <2>10, IvTP!SMTT("r10")
  <2>3. IvL_DH'
    BY <1>3, <1>4, <1>5, <1>19, IvTP!SMTT("r10") DEF IvL_DH, IvExtF
  <2>4. IvL_WH'
    BY <1>3, <1>4, <1>5, <1>7, <1>19, IvTP!SMTT("r10") DEF IvL_WH, IvExtF
  <2>5. IvL_Snap'
    <3>1. CASE lm.replayAfterWalId = 1
      BY <3>1, <1>5, <1>7, IvTP!SMTT("r10") DEF IvL_Snap
    <3>2. CASE lm.replayAfterWalId # 1
      <4>1. lm.replayAfterWalId - 1 \in DOMAIN snapshot
            /\ IvHPh(snapshot[lm.replayAfterWalId - 1], lm.replayAfterWalId, hist)
        BY <3>2, <1>19, IvTP!SMTT("r10") DEF IvL_Snap
      <4>2. snapshot[lm.replayAfterWalId - 1] \in Seq(Values) /\ lm.replayAfterWalId \in Int
            /\ he \in HistoryEntryType /\ he.walId >= lm.replayAfterWalId
        BY <4>1, <1>3, <1>4, IvTP!SMTT("r10") DEF IvInv, TypeOK, ManifestType, HistoryEntryType
      <4>3. IvHPh(snapshot[lm.replayAfterWalId - 1], lm.replayAfterWalId, Append(hist, he))
        BY <4>1, <4>2, <1>3, IvHPhApp, IvTP!SMTT("r10")
      <4> QED BY <3>2, <4>1, <4>3, <1>5, <1>7, IvTP!SMTT("r10") DEF IvL_Snap
    <3> QED BY <3>1, <3>2, IvTP!SMTT("r10")
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, IvTP!SMTT("r10") DEF IvWalInv
<1>13. \A gc \in GarbageCollectors : IvGcInv(gc)'
  <2> SUFFICES ASSUME NEW gc \in GarbageCollectors PROVE IvGcInv(gc)'
    BY IvTP!SMTT("r10")
  <2>1. /\ IvG_TyS(gcState[gc], gcType[gc]) /\ IvG_ManS(gcState[gc], gcManifest[gc], lm)
        /\ IvG_BndS(gcState[gc], gcBoundary[gc], boundary) /\ IvG_AdvS(gcState[gc], gcBoundary[gc], gcManifest[gc])
        /\ IvG_DelS(gcState[gc], gcType[gc], gcBoundary[gc], boundary) /\ IvG_LwS(gcLastWalId[gc], lw)
        /\ IvGLocType(gcType[gc], gcState[gc], gcLastWalId[gc], gcBoundary[gc], gcManifest[gc])
    BY IvGOld, IvTP!SMTT("r10")
  <2>2. IvG_LwS(gcLastWalId[gc], lw + 1)
    BY <2>1, <1>3, IvTP!SMTT("r10") DEF IvG_LwS, IvGLocType
  <2> QED BY <2>1, <2>2, <1>5, <1>6, <1>7, IvTP!SMTT("r10") DEF IvGcInv, IvGcInvS
<1>14. IvWInv(w)'
  <2>1. IvWInvS(READY, ep, man, ld, nx + 1, Append(md, v), rid, lm, lw + 1, bmid, wal', snapshot, Append(hist, he))

    <3>1. IvW_ChkS(ld)
      BY <1>2, IvTP!SMTT("r5")
    <3>2. /\ IvW_EpValS(READY, ep, man, ld)
          /\ IvW_CBS(READY, man, lm, bmid)
          /\ IvW_FenS(READY, ep, lm)
          /\ IvW_NxAS(READY, nx + 1, lw + 1)
          /\ IvW_NxBS(READY, nx + 1, lw + 1)
          /\ IvW_ClaimS(READY, man, nx + 1)
          /\ IvW_NFS(READY, man, ep, ld, lm)
          /\ IvO_RepS(READY, man, ep, nx + 1, lm)
          /\ IvO_ValidS(READY, man, ep, ld, lm)
          /\ IvO_NFS(READY, man, ep, lm)
          /\ IvO_ReplayS(READY, man, ep, nx + 1, Append(md, v), rid, lm, Append(hist, he))
          /\ IvO_CommitS(READY, man, ep, nx + 1, Append(md, v), lm, snapshot)
          /\ IvW_NotNFS(READY)
      BY IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_NFS, IvO_RepS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad
    <3>3. IvW_NilS(READY, man, ld)
      BY <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NilS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>4. IvW_ManS(man, lm, lw + 1)
      BY <1>2, <1>3, <1>4, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad, ManifestType
    <3>5. IvW_ResetS(READY, ld)
      BY <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_ResetS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>6. IvW_NPosS(nx + 1)
      BY <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NPosS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>7. IvW_EpS(READY, ep, man, lm)
      BY <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>8. IvW_EpEqS(READY, ep, man)
      BY <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvW_EpEqS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>9. IvW_FrontS(READY, man, ep, ld, nx + 1, lm, lw + 1, wal')
      BY <1>2, <1>3, <1>4, IvCodesLem, IvTP!SMTT("r10") DEF IvW_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>10. IvW_HistS(READY, man, ep, ld, nx + 1, Append(md, v), lm, Append(hist, he))
      <4>1. IvHPh(md, nx, hist) /\ \A i \in 1..Len(hist) : hist[i].walId < nx
        BY <1>2, <1>3, <1>4, <1>19, IvCodesLem, IvTP!SMTT("r10") DEF IvW_HistS, IvCodes
      <4>2. IvHPh(Append(md, v), nx + 1, Append(hist, [walId |-> nx, value |-> v]))
        BY <4>1, <1>3, IvHPhApp2, IvTP!SMTT("r10")
      <4> QED BY <4>2, IvTP!SMTT("r10") DEF IvW_HistS
    <3>11. IvO_ManS(READY, man, ep, lm)
      BY <1>2, <1>3, IvCodesLem, IvTP!SMTT("r10") DEF IvO_ManS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3>12. IvO_FrontS(READY, man, ep, nx + 1, lm, lw + 1)
      BY <1>2, <1>3, <1>4, IvCodesLem, IvTP!SMTT("r10") DEF IvO_FrontS, IvCodes, IvOwnS, IvActive, IvValidate, IvPost, IvPreSt, IvLivePostS, IvWillPassS, IvNextS, IvResetLoad
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, <3>10, <3>11, <3>12, IvTP!SMTT("r10") DEF IvWInvS
  <2> QED BY <2>1, <1>5, <1>6, <1>7, <1>9, IvTP!SMTT("r10") DEF IvWInv
<1>15. \A u \in Writers \ {w} : IvWInv(u)'
  <2> SUFFICES ASSUME NEW u \in Writers \ {w} PROVE IvWInv(u)'
    BY IvTP!SMTT("r10")
  <2>1. IvWInvS(wState[u], wEpoch[u], wManifest[u], wManifestLoad[u], wNextWalId[u],
                wMachineData[u], wReplayId[u], lm, lw, bmid, wal, snapshot, hist)
    BY IvWOld, IvTP!SMTT("r10")
  <2>2. /\ lw \in Nat /\ wNextWalId[u] \in Nat /\ wMachineData[u] \in Seq(Values) /\ hist \in Seq(HistoryEntryType)
        /\ wManifest[u] \in ManifestType \cup {NIL}
        /\ lw + 1 \notin DOMAIN wal /\ IvExtF(wal, lw + 1, de, wal')
        /\ \A i \in DOMAIN wal : i <= lw
        /\ he \in HistoryEntryType /\ he.walId = lw + 1
        /\ ~(IvLivePostS(wState[u], wManifest[u], wEpoch[u], wManifestLoad[u], lm) /\ IvNextS(wState[u], wNextWalId[u]) = lw + 1)
        /\ ~(IvOwnS(wState[u], wManifest[u], wEpoch[u], lm) /\ wState[u] \in IvPost)
    BY <1>3, <1>4, <1>6, <1>8, <1>19, IvWType, IvTP!SMTT("r10") DEF IvOwn, IvLivePost, IvNext, HistoryEntryType
  <2>3. IvWInvS(wState[u], wEpoch[u], wManifest[u], wManifestLoad[u], wNextWalId[u],
                wMachineData[u], wReplayId[u], lm, lw + 1, bmid, wal', snapshot, Append(hist, he))
    BY <2>1, <2>2, IvOtherAppendS, IvTP!Zenon
  <2>4. IvSame(u)
    BY <1>9, IvTP!SMTT("r10")
  <2> QED BY <2>3, <2>4, <1>5, <1>6, <1>7, IvTP!SMTT("r10") DEF IvWInv, IvSame
<1>16. IvPairInv'
  <2>1. \A x \in Writers : /\ (IvOwn(x)' <=> IvOwn(x)) /\ (IvLivePre(x)' <=> IvLivePre(x))
                           /\ (IvLivePost(x)' <=> IvLivePost(x)) /\ wState'[x] = wState[x]
    BY <1>5, <1>7, <1>9, IvTP!SMTT("r10") DEF IvOwn, IvLivePre, IvLivePost, IvSame
  <2>2. \A u \in Writers \ {w} : IvNext(u)' = IvNext(u)
    BY <1>9, IvTP!SMTT("r10") DEF IvNext, IvSame
  <2>3. IvNext(w)' = lw + 2 /\ ~IvLivePre(w)
    BY <1>3, <1>4, <1>9, IvCodesLem, IvTP!SMTT("r10") DEF IvNext, IvNextS, IvLivePre, IvLivePreS, IvCodes
  <2>4. IvP_Uniq' /\ IvP_Ex'
    BY <2>1, <1>7, IvTP!SMTT("r10") DEF IvInv, IvPairInv, IvP_Uniq, IvP_Ex
  <2>5. IvP_Pre'
    BY <2>1, <2>2, <2>3, <1>6, <1>3, IvFacts, IvTP!SMTT("r10") DEF IvInv, IvPairInv, IvP_Pre
  <2>6. IvP_Post'
    <3>1. \A u \in Writers \ {w} : IvLivePost(u) => IvNext(u) <= lw + 1
      BY IvLiveNextW, IvTP!SMTT("r10")
    <3>2. \A u \in Writers : IvNext(u) \in Nat
      BY IvFacts, IvTP!SMTT("r10")
    <3> QED BY <3>1, <3>2, <2>1, <2>2, <2>3, <1>6, <1>3, IvTP!SMTT("r10") DEF IvP_Post
  <2> QED BY <2>4, <2>5, <2>6, IvTP!SMTT("r10") DEF IvPairInv
<1>17. \A u \in Writers : IvWInv(u)'
  BY <1>14, <1>15, IvTP!SMTT("r10")
<1> QED BY <1>10, <1>11, <1>12, <1>13, <1>17, <1>16, IvTP!SMTT("r10") DEF IvInv
IvM0 == [id |-> 1, writerEpoch |-> 0, replayAfterWalId |-> 1]

LEMMA IvInitManL == DOMAIN (<<>> @@ (0 :> IvM0)) = {0} /\ (<<>> @@ (0 :> IvM0))[0] = IvM0
  BY IvTP!Isa DEF IvM0

IvInitX ==
    /\ DOMAIN manifest = {0} /\ manifest[0] = IvM0
    /\ wal = <<>>
    /\ snapshot = <<>>
    /\ boundary = [manifestId |-> 0, version |-> 0]
    /\ wState = [w \in Writers |-> IDLE]
    /\ wEpoch = [w \in Writers |-> 0]
    /\ wManifest = [w \in Writers |-> NIL]
    /\ wManifestLoad = [w \in Writers |-> [loaded  |-> FALSE, checked |-> FALSE, valid   |-> FALSE]]
    /\ wNextWalId = [w \in Writers |-> 1]
    /\ wMachineData = [w \in Writers |-> <<>>]
    /\ wReplayId = [w \in Writers |-> 0]
    /\ gcType = [gc \in GarbageCollectors |-> NIL]
    /\ gcState = [gc \in GarbageCollectors |-> IDLE]
    /\ gcLastWalId = [gc \in GarbageCollectors |-> 0]
    /\ gcBoundary = [gc \in GarbageCollectors |-> NIL]
    /\ gcManifest = [gc \in GarbageCollectors |-> NIL]
    /\ auxUsedValues = {}
    /\ auxWrittenEntries = <<>>

LEMMA IvInitXL == Init => IvInitX
  BY IvInitManL, IvTP!Zenon DEF Init, IvInitX, IvM0

LEMMA IvInitInv == Init => IvInv
<1> SUFFICES ASSUME IvInitX PROVE IvInv
  BY IvInitXL, IvTP!SMTT("r5")
<1>1. LastManifestId = 0 /\ ReadLastManifest = IvM0
  <2>1. Max(DOMAIN manifest) = 0
    BY IvMaxIs, IvTP!SMTT("r10") DEF IvInitX
  <2> QED BY <2>1, IvTP!SMTT("r10") DEF IvInitX, LastManifestId, ReadLastManifest
<1>2. LastWalId = 0 /\ DOMAIN wal = {} /\ DOMAIN snapshot = {}
  BY IvTP!SMTT("r10") DEF IvInitX, LastWalId
<1>3. TypeOK
  BY <1>2, IvTP!SMTT("r10") DEF IvInitX, TypeOK, IvM0, ManifestType, BoundaryType, MachineDataType, HistoryEntryType
<1>4. IvManInv
  BY <1>1, IvTP!SMTT("r10") DEF IvInitX, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep, IvM0
<1>5. IvWalInv
  BY <1>1, <1>2, IvTP!SMTT("r10") DEF IvInitX, IvWalInv, IvL_Max, IvL_Rep, IvL_NH, IvL_HRange, IvL_HInc, IvL_DH,
     IvL_WH, IvL_Snap, IvM0
<1>6. \A gc \in GarbageCollectors : IvGcInv(gc)
  BY <1>1, <1>2, IvCodesLem, IvTP!SMTT("r10") DEF IvInitX, IvGcInv, IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS,
     IvG_DelS, IvG_LwS, IvCodes
<1>7. \A w \in Writers : IvWInv(w)
  <2> SUFFICES ASSUME NEW w \in Writers PROVE IvWInv(w)
    BY IvTP!SMTT("r5")
  <2>1. /\ wState[w] = IDLE /\ wManifest[w] = NIL /\ wNextWalId[w] = 1 /\ wEpoch[w] = 0
        /\ wManifestLoad[w] = IvResetLoad
    BY IvTP!SMTT("r10") DEF IvInitX, IvResetLoad
  <2> QED BY <2>1, IvCodesLem, IvTP!SMTT("r10") DEF IvWInv, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS,
     IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS,
     IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvActive,
     IvValidate, IvPost, IvPreSt, IvLivePostS, IvResetLoad, IvCodes
<1>8. IvPairInv
  <2>1. \A w \in Writers : ~IvOwn(w) /\ ~IvLivePre(w) /\ ~IvLivePost(w)
    BY IvCodesLem, IvTP!SMTT("r10") DEF IvInitX, IvOwn, IvOwnS, IvActive, IvLivePre, IvLivePreS, IvLivePost,
       IvLivePostS, IvCodes
  <2> QED BY <2>1, <1>1, IvTP!SMTT("r10") DEF IvPairInv, IvP_Uniq, IvP_Pre, IvP_Post, IvP_Ex, IvM0
<1> QED BY <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, IvTP!SMTT("r10") DEF IvInv

LEMMA IvInvValid == IvInv => ValidWriters
<1> SUFFICES ASSUME IvInv PROVE ValidWriters
  BY IvTP!SMTT("r5")
<1>1. \A w \in Writers : wState[w] \notin {NOT_FOUND, ILLEGAL_STATE}
  <2> SUFFICES ASSUME NEW w \in Writers PROVE wState[w] \notin {NOT_FOUND, ILLEGAL_STATE}
    BY IvTP!SMTT("r5")
  <2>1. IvW_NotNFS(wState[w])
    BY IvWOld, IvTP!SMTT("r10") DEF IvWInvS
  <2> QED BY <2>1, IvWType, IvCodesLem, IvTP!SMTT("r10") DEF IvW_NotNFS, IvCodes
<1>2. \E w \in Writers : wState[w] /= FENCED
  <2>1. CASE ReadLastManifest.writerEpoch >= 1
    <3>1. PICK o \in Writers : IvOwn(o)
      BY <2>1, IvTP!SMTT("r10") DEF IvInv, IvPairInv, IvP_Ex
    <3> QED BY <3>1, IvCodesLem, IvTP!SMTT("r10") DEF IvOwn, IvOwnS, IvActive, IvCodes
  <2>2. CASE ~(ReadLastManifest.writerEpoch >= 1)
    <3>1. PICK w \in Writers : TRUE
      BY FiniteDomains, IvTP!SMTT("r10")
    <3>2. IvW_FenS(wState[w], wEpoch[w], ReadLastManifest) /\ wEpoch[w] \in Nat
      BY IvWOld, IvWType, IvTP!SMTT("r10") DEF IvWInvS
    <3>3. ReadLastManifest \in ManifestType
      BY IvFacts, IvTP!SMTT("r10")
    <3> QED BY <2>2, <3>2, <3>3, IvTP!SMTT("r10") DEF IvW_FenS, ManifestType
  <2> QED BY <2>1, <2>2, IvTP!SMTT("r5")
<1> QED BY <1>1, <1>2, IvTP!SMTT("r10") DEF ValidWriters

LEMMA IvInvCMD == IvInv => ConsistentMachineData
<1> SUFFICES ASSUME IvInv, NEW w \in Writers, wState[w] \in {READY, COMMIT_SNAPSHOT}
             PROVE /\ PrefixOf(wMachineData[w], auxWrittenEntries)
                   /\ IF wManifest[w].id = LastManifestId
                      THEN Len(wMachineData[w]) = Len(auxWrittenEntries)
                      ELSE TRUE
  BY IvTP!SMTT("r10") DEF ConsistentMachineData
<1> DEFINE st == wState[w]  ep == wEpoch[w]  man == wManifest[w]  ld == wManifestLoad[w]
           nx == wNextWalId[w]  md == wMachineData[w]  rid == wReplayId[w]
           lm == ReadLastManifest  lw == LastWalId  bmid == boundary.manifestId
           hist == auxWrittenEntries
<1>1. IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wal, snapshot, hist)
  BY IvWOld, IvTP!SMTT("r10")
<1>2. /\ md \in Seq(Values) /\ hist \in Seq(HistoryEntryType) /\ man \in ManifestType /\ nx \in Nat
      /\ lm \in ManifestType /\ lw \in Nat
      /\ (LastManifestId = 0 /\ lm.id = 1) \/ (LastManifestId >= 2 /\ lm.id = LastManifestId)
      /\ \A i \in 1..Len(hist) : 1 <= hist[i].walId /\ hist[i].walId <= lw
  BY IvWType, IvFacts, IvCodesLem, IvTP!SMTT("r10") DEF IvCodes, IvInv, IvWalInv, IvL_HRange
<1>3. IvHPh(md, nx, hist)
  BY <1>1, IvCodesLem, IvTP!SMTT("r10") DEF IvWInvS, IvW_HistS, IvCodes
<1>4. PrefixOf(md, hist)
  BY <1>2, <1>3, IvTP!SMTT("r10") DEF IvHPh, PrefixOf
<1>5. man.id = LastManifestId => Len(md) = Len(hist)
  <2> SUFFICES ASSUME man.id = LastManifestId PROVE Len(md) = Len(hist)
    BY IvTP!SMTT("r5")
  <2>1. man = lm
    BY <1>1, <1>2, SentinelDomain, IvTP!SMTT("r10") DEF IvWInvS, IvW_ManS, ManifestType
  <2>2. IvOwnS(st, man, ep, lm)
    BY <2>1, <1>1, <1>2, IvCodesLem, IvTP!SMTT("r10") DEF IvWInvS, IvW_EpEqS, IvOwnS, IvActive, IvValidate, IvCodes
  <2>3. nx = lw + 1
    BY <2>2, <1>1, IvCodesLem, IvTP!SMTT("r10") DEF IvWInvS, IvO_FrontS, IvPost, IvNextS, IvCodes
  <2>4. ~(Len(md) < Len(hist))
    <3> SUFFICES ASSUME Len(md) < Len(hist) PROVE FALSE
      BY IvTP!SMTT("r5")
    <3>1. Len(md) + 1 \in (Len(md) + 1)..Len(hist) /\ Len(md) + 1 \in 1..Len(hist)
      BY <1>2, IvTP!SMTT("r10")
    <3>2. hist[Len(md) + 1].walId >= nx /\ hist[Len(md) + 1].walId <= lw
      BY <3>1, <1>2, <1>3, IvTP!SMTT("r10") DEF IvHPh
    <3> QED BY <3>2, <2>3, <1>2, <3>1, IvTP!SMTT("r10") DEF HistoryEntryType
  <2> QED BY <2>4, <1>3, <1>2, IvTP!SMTT("r10") DEF IvHPh
<1> QED BY <1>4, <1>5, IvTP!SMTT("r10")

LEMMA IvInvMRCL == IvInv => ManifestRepresentsCommittedLog
<1> SUFFICES ASSUME IvInv PROVE ManifestRepresentsCommittedLog
  BY IvTP!SMTT("r5")
<1> DEFINE m == ReadLastManifest  hist == auxWrittenEntries
           snap == IF m.replayAfterWalId - 1 = 0 THEN <<>> ELSE snapshot[m.replayAfterWalId - 1]
<1>1. /\ m \in ManifestType /\ m.replayAfterWalId >= 1 /\ hist \in Seq(HistoryEntryType)
      /\ \A i \in 1..Len(hist) : 1 <= hist[i].walId /\ hist[i].walId <= LastWalId
      /\ IvL_Snap /\ IvL_WH
      /\ \A k \in DOMAIN snapshot : snapshot[k] \in Seq(Values)
  BY IvFacts, IvTP!SMTT("r10") DEF IvInv, IvWalInv, IvL_HRange, TypeOK
<1>2. snap \in Seq(Values) /\ IvHPh(snap, m.replayAfterWalId, hist)
  <2>1. CASE m.replayAfterWalId = 1
    BY <2>1, <1>1, IvTP!SMTT("r10") DEF IvHPh, HistoryEntryType
  <2>2. CASE m.replayAfterWalId # 1
    BY <2>2, <1>1, IvTP!SMTT("r10") DEF IvL_Snap, ManifestType
  <2> QED BY <2>1, <2>2, IvTP!SMTT("r5")
<1>3. PrefixOf(snap, hist)
  BY <1>2, IvTP!SMTT("r10") DEF IvHPh, PrefixOf
<1>4. \A i \in 1..Len(hist) :
        \/ /\ hist[i].walId < m.replayAfterWalId
           /\ snap[i] = hist[i].value
        \/ /\ hist[i].walId >= m.replayAfterWalId
           /\ wal[hist[i].walId].kind = DATA
           /\ wal[hist[i].walId].value = hist[i].value
  BY <1>1, <1>2, IvTP!SMTT("r10") DEF IvHPh, IvL_WH, HistoryEntryType, ManifestType
<1> QED BY <1>3, <1>4, IvTP!SMTT("r10") DEF ManifestRepresentsCommittedLog

LEMMA IvNextInv == IvInv /\ Next => IvInv'
<1> SUFFICES ASSUME IvInv, Next PROVE IvInv'
  BY IvTP!SMTT("r5")
<1>1. CASE \E w \in Writers :
             \/ StartWriter(w)
             \/ FindNextWalId(w)
             \/ ClaimEpoch(w)
             \/ CheckBoundary(w)
             \/ WriteFenceWalEntry(w)
             \/ ValidateEpochBeforeWalFenceRetry(w)
             \/ ValidateEpochBeforeReplay(w)
             \/ LoadSnapshot(w)
             \/ ReplayWAL(w)
             \/ ValidateEpochAfterReplay(w)
             \/ ValidateBeforeNotFound(w)
             \/ \E v \in Values : AppendEntryToWAL(w, v)
             \/ WriteSnapshot(w)
             \/ CommitSnapshot(w)
  <2>0. PICK w \in Writers :
             \/ StartWriter(w)
             \/ FindNextWalId(w)
             \/ ClaimEpoch(w)
             \/ CheckBoundary(w)
             \/ WriteFenceWalEntry(w)
             \/ ValidateEpochBeforeWalFenceRetry(w)
             \/ ValidateEpochBeforeReplay(w)
             \/ LoadSnapshot(w)
             \/ ReplayWAL(w)
             \/ ValidateEpochAfterReplay(w)
             \/ ValidateBeforeNotFound(w)
             \/ \E v \in Values : AppendEntryToWAL(w, v)
             \/ WriteSnapshot(w)
             \/ CommitSnapshot(w)
    BY <1>1, IvTP!SMTT("r5")
  <2>m. /\ LastManifestId \in DOMAIN manifest /\ LastManifestId \in Nat
        /\ (wState[w] # IDLE => wManifest[w] \in ManifestType)
    BY IvFacts, IvWType, IvTP!SMTT("r10")
  <2>1. CASE StartWriter(w)
    BY <2>1, IvStepStartWriter, IvTP!SMTT("r5")
  <2>2. CASE FindNextWalId(w)
    BY <2>2, IvStepFindNextWalId, IvTP!SMTT("r5")
  <2>3. CASE ClaimEpoch(w)
    <3>9. IvClaimEpochX(w)
      BY <2>3, IvClaimX, IvTP!SMTT("r5")
    <3>0. wManifest[w].id + 1 \in Nat
      BY <3>9, <2>m, IvCodesLem, IvTP!SMTT("r10") DEF IvClaimEpochX, ManifestType, IvCodes
    <3>1. CASE wManifest[w].id + 1 \in DOMAIN manifest
      BY <2>3, <3>1, IvStepClaimA, IvTP!SMTT("r5")
    <3>2. CASE wManifest[w].id + 1 \notin DOMAIN manifest /\ wManifest[w].id + 1 < LastManifestId
      BY <2>3, <3>2, IvStepClaimB2, IvTP!SMTT("r5")
    <3>3. CASE wManifest[w].id + 1 \notin DOMAIN manifest /\ wManifest[w].id + 1 > LastManifestId
      BY <2>3, <3>3, IvStepClaimB1, IvTP!SMTT("r5")
    <3> QED BY <3>0, <3>1, <3>2, <3>3, <2>m, IvTP!SMTT("r10")
  <2>4. CASE CheckBoundary(w)
    BY <2>4, IvStepCheckBoundary, IvTP!SMTT("r5")
  <2>5. CASE WriteFenceWalEntry(w)
    <3>1. CASE wNextWalId[w] \in DOMAIN wal
      BY <2>5, <3>1, IvStepWriteFenceA, IvTP!SMTT("r5")
    <3>2. CASE wNextWalId[w] \notin DOMAIN wal
      BY <2>5, <3>2, IvStepWriteFenceB, IvTP!SMTT("r5")
    <3> QED BY <3>1, <3>2, IvTP!SMTT("r5")
  <2>6. CASE ValidateEpochBeforeWalFenceRetry(w)
    BY <2>6, IvStepValRetry, IvTP!SMTT("r5")
  <2>7. CASE ValidateEpochBeforeReplay(w)
    BY <2>7, IvStepValReplay, IvTP!SMTT("r5")
  <2>8. CASE LoadSnapshot(w)
    BY <2>8, IvStepLoadSnapshot, IvTP!SMTT("r5")
  <2>9. CASE ReplayWAL(w)
    BY <2>9, IvStepReplayWAL, IvTP!SMTT("r5")
  <2>10. CASE ValidateEpochAfterReplay(w)
    BY <2>10, IvStepValAfter, IvTP!SMTT("r5")
  <2>11. CASE ValidateBeforeNotFound(w)
    BY <2>11, IvStepValNotFound, IvTP!SMTT("r5")
  <2>12. CASE \E v \in Values : AppendEntryToWAL(w, v)
    <3>0. PICK v \in Values : AppendEntryToWAL(w, v)
      BY <2>12, IvTP!SMTT("r5")
    <3>1. CASE wNextWalId[w] \in DOMAIN wal
      BY <3>0, <3>1, IvStepAppendA, IvTP!SMTT("r5")
    <3>2. CASE wNextWalId[w] \notin DOMAIN wal
      BY <3>0, <3>2, IvStepAppendB, IvTP!SMTT("r5")
    <3> QED BY <3>1, <3>2, IvTP!SMTT("r5")
  <2>13. CASE WriteSnapshot(w)
    BY <2>13, IvStepWriteSnapshot, IvTP!SMTT("r5")
  <2>14. CASE CommitSnapshot(w)
    <3>9. IvCommitX(w)
      BY <2>14, IvCommitXL, IvTP!SMTT("r5")
    <3>0. wManifest[w].id + 1 \in Nat
      BY <3>9, <2>m, IvCodesLem, IvTP!SMTT("r10") DEF IvCommitX, ManifestType, IvCodes
    <3>1. CASE wManifest[w].id + 1 \in DOMAIN manifest
      BY <2>14, <3>1, IvStepCommitA, IvTP!SMTT("r5")
    <3>2. CASE wManifest[w].id + 1 \notin DOMAIN manifest /\ wManifest[w].id + 1 < LastManifestId
      BY <2>14, <3>2, IvStepCommitB2, IvTP!SMTT("r5")
    <3>3. CASE wManifest[w].id + 1 \notin DOMAIN manifest /\ wManifest[w].id + 1 > LastManifestId
      BY <2>14, <3>3, IvStepCommitB1, IvTP!SMTT("r5")
    <3> QED BY <3>0, <3>1, <3>2, <3>3, <2>m, IvTP!SMTT("r10")
  <2> QED BY <2>0, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14,
             IvTP!SMTT("r10")
<1>2. CASE \E gc \in GarbageCollectors :
             \/ StartGC(gc)
             \/ LoadGcBoundary(gc)
             \/ ComputeMaxManifestId(gc)
             \/ AdvanceGcBoundary(gc)
             \/ DeleteManifest(gc)
             \/ FindLastWalId(gc)
             \/ DeleteWalEntry(gc)
             \/ DeleteSnapshot(gc)
  <2>0. PICK gc \in GarbageCollectors :
             \/ StartGC(gc)
             \/ LoadGcBoundary(gc)
             \/ ComputeMaxManifestId(gc)
             \/ AdvanceGcBoundary(gc)
             \/ DeleteManifest(gc)
             \/ FindLastWalId(gc)
             \/ DeleteWalEntry(gc)
             \/ DeleteSnapshot(gc)
    BY <1>2, IvTP!SMTT("r5")
  <2>1. CASE StartGC(gc)
    BY <2>1, IvStepStartGC, IvTP!SMTT("r5")
  <2>2. CASE LoadGcBoundary(gc)
    BY <2>2, IvStepLoadGcBoundary, IvTP!SMTT("r5")
  <2>3. CASE ComputeMaxManifestId(gc)
    BY <2>3, IvStepComputeMax, IvTP!SMTT("r5")
  <2>4. CASE AdvanceGcBoundary(gc)
    <3>1. CASE gcBoundary[gc].version = boundary.version /\ gcBoundary[gc].manifestId > boundary.manifestId
      BY <2>4, <3>1, IvStepAdvanceGlobal, IvTP!SMTT("r5")
    <3>2. CASE ~(gcBoundary[gc].version = boundary.version /\ gcBoundary[gc].manifestId > boundary.manifestId)
      BY <2>4, <3>2, IvStepAdvanceLocal, IvTP!SMTT("r5")
    <3> QED BY <3>1, <3>2, IvTP!SMTT("r5")
  <2>5. CASE DeleteManifest(gc)
    BY <2>5, IvStepDeleteManifest, IvTP!SMTT("r5")
  <2>6. CASE FindLastWalId(gc)
    BY <2>6, IvStepFindLastWalId, IvTP!SMTT("r5")
  <2>7. CASE DeleteWalEntry(gc)
    BY <2>7, IvStepDeleteWal, IvTP!SMTT("r5")
  <2>8. CASE DeleteSnapshot(gc)
    BY <2>8, IvStepDeleteSnap, IvTP!SMTT("r5")
  <2> QED BY <2>0, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, IvTP!SMTT("r10")
<1> QED BY <1>1, <1>2, IvTP!SMTT("r10") DEF Next

LEMMA IvStutter == IvInv /\ UNCHANGED vars => IvInv'
<1> SUFFICES ASSUME IvInv, UNCHANGED vars PROVE IvInv'
  BY IvTP!SMTT("r5")
<1>1. UNCHANGED <<manifest, boundary, wal, snapshot, wState, wEpoch, wManifest, wManifestLoad, wNextWalId,
                  wMachineData, wReplayId, gcType, gcState, gcLastWalId, gcBoundary, gcManifest,
                  auxUsedValues, auxWrittenEntries>>
  BY IvTP!SMTT("r10") DEF vars, storeVars, writerVars, gcVars, auxVars
<1>2. ReadLastManifest' = ReadLastManifest /\ LastWalId' = LastWalId /\ LastManifestId' = LastManifestId
  BY <1>1, IvTP!SMTT("r10") DEF ReadLastManifest, LastWalId, LastManifestId
<1>3. TypeOK'
  BY <1>1, IvTP!SMTT("r10") DEF IvInv, TypeOK
<1>4. IvManInv' /\ IvWalInv'
  BY <1>1, <1>2, IvTP!SMTT("r10") DEF IvInv, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep,
     IvWalInv, IvL_Max, IvL_Rep, IvL_NH, IvL_HRange, IvL_HInc, IvL_DH, IvL_WH, IvL_Snap
<1>5. (\A g \in GarbageCollectors : IvGcInv(g)') /\ (\A u \in Writers : IvWInv(u)')
  BY <1>1, <1>2, IvTP!SMTT("r10") DEF IvInv, IvGcInv, IvWInv
<1>6. IvPairInv'
  <2>1. \A u \in Writers : /\ (IvOwn(u)' <=> IvOwn(u)) /\ (IvLivePre(u)' <=> IvLivePre(u))
                           /\ (IvLivePost(u)' <=> IvLivePost(u)) /\ IvNext(u)' = IvNext(u)
                           /\ wState'[u] = wState[u]
    BY <1>1, <1>2, IvTP!SMTT("r10") DEF IvOwn, IvLivePre, IvLivePost, IvNext
  <2> QED BY <2>1, <1>2, IvTP!SMTT("r10") DEF IvInv, IvPairInv, IvP_Uniq, IvP_Pre, IvP_Post, IvP_Ex
<1> QED BY <1>3, <1>4, <1>5, <1>6, IvTP!SMTT("r10") DEF IvInv

LEMMA IvSpecInv == Spec => []IvInv
<1>1. Init => IvInv
  BY IvInitInv
<1>2. IvInv /\ [Next]_vars => IvInv'
  BY IvNextInv, IvStutter, IvTP!SMTT("r5")
<1> QED BY <1>1, <1>2, IvTP!PTL DEF Spec
\* END AGENT HELPERS

THEOREM TypeOKInvariant == /\ (Spec => []TypeOK)
    /\ (GivenInvariant => TypeOK)
    /\ (Init => GivenInvariant)
    /\ ([][GivenInvariant /\ Next => GivenInvariant']_vars)
\* BEGIN AGENT PROOF SlateDBWAL/SlateDBWALProof_TypeOKInvariant.tla
<1>1. GivenInvariant => TypeOK
  BY IvTP!SMTT("r5") DEF GivenInvariant, IvInv
<1>2. Init => GivenInvariant
  BY IvInitInv, IvTP!SMTT("r5") DEF GivenInvariant
<1>3. GivenInvariant /\ Next => GivenInvariant'
  BY IvNextInv, IvTP!SMTT("r5") DEF GivenInvariant
<1>4. Spec => []TypeOK
  <2>1. IvInv => TypeOK
    BY IvTP!SMTT("r5") DEF IvInv
  <2> QED BY IvSpecInv, <2>1, IvTP!PTL
<1>5. [][GivenInvariant /\ Next => GivenInvariant']_vars
  BY <1>3, IvTP!PTL
<1> QED BY <1>1, <1>2, <1>4, <1>5, IvTP!SMTT("r5")
\* END AGENT PROOF SlateDBWAL/SlateDBWALProof_TypeOKInvariant.tla

THEOREM ValidWritersInvariant == /\ (Spec => []ValidWriters)
    /\ (GivenInvariant => ValidWriters)
\* BEGIN AGENT PROOF SlateDBWAL/SlateDBWALProof_ValidWritersInvariant.tla
<1>1. GivenInvariant => ValidWriters
  BY IvInvValid, IvTP!SMTT("r5") DEF GivenInvariant
<1>2. Spec => []ValidWriters
  BY IvSpecInv, IvInvValid, IvTP!PTL
<1> QED BY <1>1, <1>2, IvTP!SMTT("r5")
\* END AGENT PROOF SlateDBWAL/SlateDBWALProof_ValidWritersInvariant.tla

THEOREM ConsistentMachineDataInvariant == /\ (Spec => []ConsistentMachineData)
    /\ (GivenInvariant => ConsistentMachineData)
\* BEGIN AGENT PROOF SlateDBWAL/SlateDBWALProof_ConsistentMachineDataInvariant.tla
<1>1. GivenInvariant => ConsistentMachineData
  BY IvInvCMD, IvTP!SMTT("r5") DEF GivenInvariant
<1>2. Spec => []ConsistentMachineData
  BY IvSpecInv, IvInvCMD, IvTP!PTL
<1> QED BY <1>1, <1>2, IvTP!SMTT("r5")
\* END AGENT PROOF SlateDBWAL/SlateDBWALProof_ConsistentMachineDataInvariant.tla

THEOREM ManifestRepresentsCommittedLogInvariant == /\ (Spec => []ManifestRepresentsCommittedLog)
    /\ (GivenInvariant => ManifestRepresentsCommittedLog)
\* BEGIN AGENT PROOF SlateDBWAL/SlateDBWALProof_ManifestRepresentsCommittedLogInvariant.tla
<1>1. GivenInvariant => ManifestRepresentsCommittedLog
  BY IvInvMRCL, IvTP!SMTT("r5") DEF GivenInvariant
<1>2. Spec => []ManifestRepresentsCommittedLog
  BY IvSpecInv, IvInvMRCL, IvTP!PTL
<1> QED BY <1>1, <1>2, IvTP!SMTT("r5")
\* END AGENT PROOF SlateDBWAL/SlateDBWALProof_ManifestRepresentsCommittedLogInvariant.tla
====
