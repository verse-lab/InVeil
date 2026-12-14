---- MODULE SlateDBWALProof ----
EXTENDS SlateDBWALProofDefs

\* BEGIN AGENT HELPERS
LOCAL TLP == INSTANCE TLAPS
LOCAL FST == INSTANCE FiniteSetTheorems
LOCAL FSE == INSTANCE FiniteSetsExtTheorems

LEMMA IvFSBridge == /\ \A S : FST!IsFiniteSet(S) <=> IsFiniteSet(S)
                    /\ \A S : FST!Cardinality(S) = Cardinality(S)
  BY TLP!Zenon DEF FST!IsFiniteSet, IsFiniteSet, FST!Cardinality, Cardinality

LEMMA IvMaxBridge == \A S : FSE!Max(S) = Max(S)
  BY TLP!Zenon DEF FSE!Max, Max

IvLbl == <<IDLE, FIND_NEXT_WAL_ID, CLAIM_EPOCH, CHECK_BOUNDARY, WRITE_FENCE,
           VALIDATE_BEFORE_RETRY, VALIDATE_BEFORE_REPLAY, VALIDATE_BEFORE_NOT_FOUND,
           LOAD_SNAPSHOT, REPLAY_WAL, VALIDATE_AFTER_REPLAY, READY, COMMIT_SNAPSHOT,
           FENCED, NOT_FOUND, MANIFEST_GC, WAL_GC, LOAD_BOUNDARY, COMPUTE_BOUNDARY,
           ADVANCE_BOUNDARY, FIND_LAST_WAL_ID, DELETE, DONE, DATA, FENCE, ILLEGAL_STATE>>

LEMMA IvLblInj == \A i, j \in 1..26 : i # j => IvLbl[i] # IvLbl[j]
<1> SUFFICES ASSUME NEW i \in 1..26, NEW j \in 1..26, i # j, IvLbl[i] = IvLbl[j]
             PROVE FALSE
  OBVIOUS
<1> DEFINE S == {IDLE, FIND_NEXT_WAL_ID, CLAIM_EPOCH, CHECK_BOUNDARY, WRITE_FENCE,
                 VALIDATE_BEFORE_RETRY, VALIDATE_BEFORE_REPLAY, VALIDATE_BEFORE_NOT_FOUND,
                 LOAD_SNAPSHOT, REPLAY_WAL, VALIDATE_AFTER_REPLAY, READY, COMMIT_SNAPSHOT,
                 FENCED, NOT_FOUND, MANIFEST_GC, WAL_GC, LOAD_BOUNDARY, COMPUTE_BOUNDARY,
                 ADVANCE_BOUNDARY, FIND_LAST_WAL_ID, DELETE, DONE, DATA, FENCE, ILLEGAL_STATE}
<1> DEFINE D == (1..26) \ {j}
<1>1. S = {IvLbl[k] : k \in D}
  <2>1. \A k \in 1..26 : IvLbl[k] \in {IvLbl[m] : m \in D}
    BY DEF IvLbl
  <2>2. S = {IvLbl[k] : k \in 1..26}
    BY DEF IvLbl
  <2> QED BY <2>1, <2>2
<1>2. IsFiniteSet(D) /\ Cardinality(D) = 25
  <2>1. IsFiniteSet(1..26) /\ Cardinality(1..26) = 26
    BY FST!FS_Interval, IvFSBridge
  <2> QED BY <2>1, FST!FS_RemoveElement, IvFSBridge
<1>3. Cardinality({IvLbl[k] : k \in D}) <= Cardinality(D)
  <2> DEFINE f == [k \in D |-> IvLbl[k]]
  <2>1. f \in FST!Surjection(D, {IvLbl[k] : k \in D})
    BY DEF FST!Surjection
  <2> QED BY <2>1, <1>2, FST!FS_Surjection, IvFSBridge
<1> QED BY <1>1, <1>2, <1>3, DistinctLabels

LEMMA IvDist1 ==
     IDLE # FIND_NEXT_WAL_ID
  /\ IDLE # CLAIM_EPOCH
  /\ IDLE # CHECK_BOUNDARY
  /\ IDLE # WRITE_FENCE
  /\ IDLE # VALIDATE_BEFORE_RETRY
  /\ IDLE # VALIDATE_BEFORE_REPLAY
  /\ IDLE # VALIDATE_BEFORE_NOT_FOUND
  /\ IDLE # LOAD_SNAPSHOT
  /\ IDLE # REPLAY_WAL
  /\ IDLE # VALIDATE_AFTER_REPLAY
  /\ IDLE # READY
  /\ IDLE # COMMIT_SNAPSHOT
  /\ IDLE # FENCED
  /\ IDLE # NOT_FOUND
  /\ IDLE # ILLEGAL_STATE
  /\ FIND_NEXT_WAL_ID # CLAIM_EPOCH
  /\ FIND_NEXT_WAL_ID # CHECK_BOUNDARY
  /\ FIND_NEXT_WAL_ID # WRITE_FENCE
  /\ FIND_NEXT_WAL_ID # VALIDATE_BEFORE_RETRY
  /\ FIND_NEXT_WAL_ID # VALIDATE_BEFORE_REPLAY
  /\ FIND_NEXT_WAL_ID # VALIDATE_BEFORE_NOT_FOUND
  /\ FIND_NEXT_WAL_ID # LOAD_SNAPSHOT
  /\ FIND_NEXT_WAL_ID # REPLAY_WAL
  /\ FIND_NEXT_WAL_ID # VALIDATE_AFTER_REPLAY
  /\ FIND_NEXT_WAL_ID # READY
  /\ FIND_NEXT_WAL_ID # COMMIT_SNAPSHOT
  /\ FIND_NEXT_WAL_ID # FENCED
  /\ FIND_NEXT_WAL_ID # NOT_FOUND
  /\ FIND_NEXT_WAL_ID # ILLEGAL_STATE
  /\ CLAIM_EPOCH # CHECK_BOUNDARY
  /\ CLAIM_EPOCH # WRITE_FENCE
  /\ CLAIM_EPOCH # VALIDATE_BEFORE_RETRY
  /\ CLAIM_EPOCH # VALIDATE_BEFORE_REPLAY
  /\ CLAIM_EPOCH # VALIDATE_BEFORE_NOT_FOUND
  /\ CLAIM_EPOCH # LOAD_SNAPSHOT
  /\ CLAIM_EPOCH # REPLAY_WAL
  /\ CLAIM_EPOCH # VALIDATE_AFTER_REPLAY
  /\ CLAIM_EPOCH # READY
  /\ CLAIM_EPOCH # COMMIT_SNAPSHOT
  /\ CLAIM_EPOCH # FENCED
  BY IvLblInj DEF IvLbl

LEMMA IvDist2 ==
     CLAIM_EPOCH # NOT_FOUND
  /\ CLAIM_EPOCH # ILLEGAL_STATE
  /\ CHECK_BOUNDARY # WRITE_FENCE
  /\ CHECK_BOUNDARY # VALIDATE_BEFORE_RETRY
  /\ CHECK_BOUNDARY # VALIDATE_BEFORE_REPLAY
  /\ CHECK_BOUNDARY # VALIDATE_BEFORE_NOT_FOUND
  /\ CHECK_BOUNDARY # LOAD_SNAPSHOT
  /\ CHECK_BOUNDARY # REPLAY_WAL
  /\ CHECK_BOUNDARY # VALIDATE_AFTER_REPLAY
  /\ CHECK_BOUNDARY # READY
  /\ CHECK_BOUNDARY # COMMIT_SNAPSHOT
  /\ CHECK_BOUNDARY # FENCED
  /\ CHECK_BOUNDARY # NOT_FOUND
  /\ CHECK_BOUNDARY # ILLEGAL_STATE
  /\ WRITE_FENCE # VALIDATE_BEFORE_RETRY
  /\ WRITE_FENCE # VALIDATE_BEFORE_REPLAY
  /\ WRITE_FENCE # VALIDATE_BEFORE_NOT_FOUND
  /\ WRITE_FENCE # LOAD_SNAPSHOT
  /\ WRITE_FENCE # REPLAY_WAL
  /\ WRITE_FENCE # VALIDATE_AFTER_REPLAY
  /\ WRITE_FENCE # READY
  /\ WRITE_FENCE # COMMIT_SNAPSHOT
  /\ WRITE_FENCE # FENCED
  /\ WRITE_FENCE # NOT_FOUND
  /\ WRITE_FENCE # ILLEGAL_STATE
  /\ VALIDATE_BEFORE_RETRY # VALIDATE_BEFORE_REPLAY
  /\ VALIDATE_BEFORE_RETRY # VALIDATE_BEFORE_NOT_FOUND
  /\ VALIDATE_BEFORE_RETRY # LOAD_SNAPSHOT
  /\ VALIDATE_BEFORE_RETRY # REPLAY_WAL
  /\ VALIDATE_BEFORE_RETRY # VALIDATE_AFTER_REPLAY
  /\ VALIDATE_BEFORE_RETRY # READY
  /\ VALIDATE_BEFORE_RETRY # COMMIT_SNAPSHOT
  /\ VALIDATE_BEFORE_RETRY # FENCED
  /\ VALIDATE_BEFORE_RETRY # NOT_FOUND
  /\ VALIDATE_BEFORE_RETRY # ILLEGAL_STATE
  /\ VALIDATE_BEFORE_REPLAY # VALIDATE_BEFORE_NOT_FOUND
  /\ VALIDATE_BEFORE_REPLAY # LOAD_SNAPSHOT
  /\ VALIDATE_BEFORE_REPLAY # REPLAY_WAL
  /\ VALIDATE_BEFORE_REPLAY # VALIDATE_AFTER_REPLAY
  /\ VALIDATE_BEFORE_REPLAY # READY
  BY IvLblInj DEF IvLbl

LEMMA IvDist3 ==
     VALIDATE_BEFORE_REPLAY # COMMIT_SNAPSHOT
  /\ VALIDATE_BEFORE_REPLAY # FENCED
  /\ VALIDATE_BEFORE_REPLAY # NOT_FOUND
  /\ VALIDATE_BEFORE_REPLAY # ILLEGAL_STATE
  /\ VALIDATE_BEFORE_NOT_FOUND # LOAD_SNAPSHOT
  /\ VALIDATE_BEFORE_NOT_FOUND # REPLAY_WAL
  /\ VALIDATE_BEFORE_NOT_FOUND # VALIDATE_AFTER_REPLAY
  /\ VALIDATE_BEFORE_NOT_FOUND # READY
  /\ VALIDATE_BEFORE_NOT_FOUND # COMMIT_SNAPSHOT
  /\ VALIDATE_BEFORE_NOT_FOUND # FENCED
  /\ VALIDATE_BEFORE_NOT_FOUND # NOT_FOUND
  /\ VALIDATE_BEFORE_NOT_FOUND # ILLEGAL_STATE
  /\ LOAD_SNAPSHOT # REPLAY_WAL
  /\ LOAD_SNAPSHOT # VALIDATE_AFTER_REPLAY
  /\ LOAD_SNAPSHOT # READY
  /\ LOAD_SNAPSHOT # COMMIT_SNAPSHOT
  /\ LOAD_SNAPSHOT # FENCED
  /\ LOAD_SNAPSHOT # NOT_FOUND
  /\ LOAD_SNAPSHOT # ILLEGAL_STATE
  /\ REPLAY_WAL # VALIDATE_AFTER_REPLAY
  /\ REPLAY_WAL # READY
  /\ REPLAY_WAL # COMMIT_SNAPSHOT
  /\ REPLAY_WAL # FENCED
  /\ REPLAY_WAL # NOT_FOUND
  /\ REPLAY_WAL # ILLEGAL_STATE
  /\ VALIDATE_AFTER_REPLAY # READY
  /\ VALIDATE_AFTER_REPLAY # COMMIT_SNAPSHOT
  /\ VALIDATE_AFTER_REPLAY # FENCED
  /\ VALIDATE_AFTER_REPLAY # NOT_FOUND
  /\ VALIDATE_AFTER_REPLAY # ILLEGAL_STATE
  /\ READY # COMMIT_SNAPSHOT
  /\ READY # FENCED
  /\ READY # NOT_FOUND
  /\ READY # ILLEGAL_STATE
  /\ COMMIT_SNAPSHOT # FENCED
  /\ COMMIT_SNAPSHOT # NOT_FOUND
  /\ COMMIT_SNAPSHOT # ILLEGAL_STATE
  /\ FENCED # NOT_FOUND
  /\ FENCED # ILLEGAL_STATE
  /\ NOT_FOUND # ILLEGAL_STATE
  BY IvLblInj DEF IvLbl

LEMMA IvDist4 ==
     IDLE # LOAD_BOUNDARY
  /\ IDLE # COMPUTE_BOUNDARY
  /\ IDLE # ADVANCE_BOUNDARY
  /\ IDLE # FIND_LAST_WAL_ID
  /\ IDLE # DELETE
  /\ IDLE # DONE
  /\ LOAD_BOUNDARY # COMPUTE_BOUNDARY
  /\ LOAD_BOUNDARY # ADVANCE_BOUNDARY
  /\ LOAD_BOUNDARY # FIND_LAST_WAL_ID
  /\ LOAD_BOUNDARY # DELETE
  /\ LOAD_BOUNDARY # DONE
  /\ LOAD_BOUNDARY # ILLEGAL_STATE
  /\ COMPUTE_BOUNDARY # ADVANCE_BOUNDARY
  /\ COMPUTE_BOUNDARY # FIND_LAST_WAL_ID
  /\ COMPUTE_BOUNDARY # DELETE
  /\ COMPUTE_BOUNDARY # DONE
  /\ COMPUTE_BOUNDARY # ILLEGAL_STATE
  /\ ADVANCE_BOUNDARY # FIND_LAST_WAL_ID
  /\ ADVANCE_BOUNDARY # DELETE
  /\ ADVANCE_BOUNDARY # DONE
  /\ ADVANCE_BOUNDARY # ILLEGAL_STATE
  /\ FIND_LAST_WAL_ID # DELETE
  /\ FIND_LAST_WAL_ID # DONE
  /\ FIND_LAST_WAL_ID # ILLEGAL_STATE
  /\ DELETE # DONE
  /\ DELETE # ILLEGAL_STATE
  /\ DONE # ILLEGAL_STATE
  /\ DATA # FENCE
  /\ MANIFEST_GC # WAL_GC
  BY IvLblInj DEF IvLbl


IvAdd(f, d, e) == [x \in DOMAIN f \cup {d} |-> IF x \in DOMAIN f THEN f[x] ELSE e]

LEMMA IvAddEq == \A f, d, e : f @@ (d :> e) = IvAdd(f, d, e)
  BY TLP!Isa DEF IvAdd

LEMMA IvAddFacts ==
  ASSUME NEW f, NEW d, NEW e
  PROVE /\ DOMAIN IvAdd(f, d, e) = DOMAIN f \cup {d}
        /\ d \notin DOMAIN f => IvAdd(f, d, e)[d] = e
        /\ \A x \in DOMAIN f : IvAdd(f, d, e)[x] = f[x]
  BY TLP!SMTT("r30") DEF IvAdd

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

IvWLoc(u) == /\ wState'[u] = wState[u]
             /\ wEpoch'[u] = wEpoch[u]
             /\ wManifest'[u] = wManifest[u]
             /\ wManifestLoad'[u] = wManifestLoad[u]
             /\ wNextWalId'[u] = wNextWalId[u]
             /\ wMachineData'[u] = wMachineData[u]
             /\ wReplayId'[u] = wReplayId[u]

IvGLoc(g) == /\ gcType'[g] = gcType[g]
             /\ gcState'[g] = gcState[g]
             /\ gcLastWalId'[g] = gcLastWalId[g]
             /\ gcBoundary'[g] = gcBoundary[g]
             /\ gcManifest'[g] = gcManifest[g]

IvLocCondS(st, ep, man, ld, nx, st2, ep2, man2, ld2, nx2, lm, lw, bmid) ==
  /\ IvOwnS(st2, man2, ep2, lm) <=> IvOwnS(st, man, ep, lm)
  /\ (IvLivePreS(st2, man2, ep2, ld2, lm, bmid) /\ ~IvOwnS(st, man, ep, lm)) =>
        (IvLivePreS(st, man, ep, ld, lm, bmid) /\ IvNextS(st2, nx2) = IvNextS(st, nx))
  /\ (IvLivePostS(st2, man2, ep2, ld2, lm) /\ IvNextS(st2, nx2) = lw + 1) =>
        (IvLivePostS(st, man, ep, ld, lm) /\ IvNextS(st, nx) = lw + 1)
  /\ (IvOwnS(st, man, ep, lm) /\ st2 \in IvPost) => st \in IvPost

IvWStates == {IDLE, FIND_NEXT_WAL_ID, CLAIM_EPOCH, CHECK_BOUNDARY, WRITE_FENCE,
              VALIDATE_BEFORE_RETRY, VALIDATE_BEFORE_REPLAY, VALIDATE_BEFORE_NOT_FOUND,
              LOAD_SNAPSHOT, REPLAY_WAL, VALIDATE_AFTER_REPLAY, READY, COMMIT_SNAPSHOT,
              FENCED, NOT_FOUND}
IvLdType == [loaded: BOOLEAN, checked: BOOLEAN, valid: BOOLEAN]

IvWInvP(w) == IvWInvS(wState'[w], wEpoch'[w], wManifest'[w], wManifestLoad'[w], wNextWalId'[w],
                      wMachineData'[w], wReplayId'[w], ReadLastManifest, LastWalId,
                      boundary.manifestId, wal, snapshot, auxWrittenEntries)
IvLocCondP(w) == IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                            wState'[w], wEpoch'[w], wManifest'[w], wManifestLoad'[w], wNextWalId'[w],
                            ReadLastManifest, LastWalId, boundary.manifestId)
IvGUnch == /\ manifest' = manifest /\ boundary' = boundary /\ wal' = wal /\ snapshot' = snapshot
           /\ gcType' = gcType /\ gcState' = gcState /\ gcLastWalId' = gcLastWalId
           /\ gcBoundary' = gcBoundary /\ gcManifest' = gcManifest
           /\ auxUsedValues' = auxUsedValues /\ auxWrittenEntries' = auxWrittenEntries

IvGcUnch == /\ manifest' = manifest /\ boundary' = boundary /\ wal' = wal /\ snapshot' = snapshot
            /\ wState' = wState /\ wEpoch' = wEpoch /\ wManifest' = wManifest
            /\ wManifestLoad' = wManifestLoad /\ wNextWalId' = wNextWalId
            /\ wMachineData' = wMachineData /\ wReplayId' = wReplayId
            /\ auxUsedValues' = auxUsedValues /\ auxWrittenEntries' = auxWrittenEntries
IvWUnch == /\ wState' = wState /\ wEpoch' = wEpoch /\ wManifest' = wManifest
           /\ wManifestLoad' = wManifestLoad /\ wNextWalId' = wNextWalId
           /\ wMachineData' = wMachineData /\ wReplayId' = wReplayId
IvGcVUnch == /\ gcType' = gcType /\ gcState' = gcState /\ gcLastWalId' = gcLastWalId
             /\ gcBoundary' = gcBoundary /\ gcManifest' = gcManifest
IvAuxUnch == auxUsedValues' = auxUsedValues /\ auxWrittenEntries' = auxWrittenEntries
IvGStates == {IDLE, LOAD_BOUNDARY, COMPUTE_BOUNDARY, ADVANCE_BOUNDARY, FIND_LAST_WAL_ID, DELETE, DONE}

IvGUnchM == /\ boundary' = boundary /\ wal' = wal /\ snapshot' = snapshot
            /\ gcType' = gcType /\ gcState' = gcState /\ gcLastWalId' = gcLastWalId
            /\ gcBoundary' = gcBoundary /\ gcManifest' = gcManifest
            /\ auxUsedValues' = auxUsedValues /\ auxWrittenEntries' = auxWrittenEntries
IvGUnchSn == /\ manifest' = manifest /\ boundary' = boundary /\ wal' = wal
             /\ gcType' = gcType /\ gcState' = gcState /\ gcLastWalId' = gcLastWalId
             /\ gcBoundary' = gcBoundary /\ gcManifest' = gcManifest
             /\ auxUsedValues' = auxUsedValues /\ auxWrittenEntries' = auxWrittenEntries
IvWInvPS(w) == IvWInvS(wState'[w], wEpoch'[w], wManifest'[w], wManifestLoad'[w], wNextWalId'[w],
                       wMachineData'[w], wReplayId'[w], ReadLastManifest, LastWalId,
                       boundary.manifestId, wal, snapshot', auxWrittenEntries)


LEMMA IvMaxChar == ASSUME NEW S \in SUBSET Int, NEW x \in S, \A y \in S : y <= x
                   PROVE Max(S) = x
  BY DEF Max

LEMMA IvLWAdd ==
  ASSUME NEW n \in Nat, n \notin DOMAIN wal, NEW e,
         DOMAIN wal \subseteq Nat, IvL_Max,
         wal' = IvAdd(wal, n, e)
  PROVE /\ DOMAIN wal' = DOMAIN wal \cup {n}
        /\ wal'[n] = e
        /\ \A i \in DOMAIN wal : wal'[i] = wal[i]
        /\ LastWalId' = IF n > LastWalId THEN n ELSE LastWalId
        /\ IvL_Max'
<1>1. /\ DOMAIN wal' = DOMAIN wal \cup {n}
      /\ wal'[n] = e
      /\ \A i \in DOMAIN wal : wal'[i] = wal[i]
  BY IvAddFacts
<1>2. LastWalId' = IF n > LastWalId THEN n ELSE LastWalId
  <2>1. CASE DOMAIN wal = {}
    <3>1. LastWalId = 0 BY <2>1 DEF LastWalId
    <3>2. Max(DOMAIN wal') = n BY <1>1, <2>1 DEF Max
    <3> QED BY <1>1, <3>1, <3>2 DEF LastWalId
  <2>2. CASE DOMAIN wal # {}
    <3>1. LastWalId = Max(DOMAIN wal) /\ LastWalId \in DOMAIN wal
          /\ \A i \in DOMAIN wal : i <= LastWalId
      BY <2>2 DEF LastWalId, IvL_Max
    <3>2. CASE n > LastWalId
      <4>1. Max(DOMAIN wal') = n BY <1>1, <3>1, <3>2, TLP!SMTT("r30") DEF Max
      <4> QED BY <1>1, <4>1, <3>2 DEF LastWalId
    <3>3. CASE ~(n > LastWalId)
      <4>1. Max(DOMAIN wal') = LastWalId
        <5>1. LastWalId \in DOMAIN wal' /\ \A y \in DOMAIN wal' : y <= LastWalId
          BY <1>1, <3>1, <3>3
        <5> QED BY <5>1, <1>1, TLP!SMTT("r30") DEF Max
      <4> QED BY <1>1, <4>1, <3>3 DEF LastWalId
    <3> QED BY <3>2, <3>3
  <2> QED BY <2>1, <2>2
<1>3. IvL_Max'
  <2>1. DOMAIN wal' # {} BY <1>1
  <2>2. CASE DOMAIN wal = {}
    BY <1>1, <1>2, <2>2 DEF LastWalId, IvL_Max
  <2>3. CASE DOMAIN wal # {}
    BY <1>1, <1>2, <2>3, TLP!SMTT("r30") DEF IvL_Max
  <2> QED BY <2>2, <2>3
<1> QED BY <1>1, <1>2, <1>3

LEMMA IvLWDel ==
  ASSUME NEW id \in DOMAIN wal, DOMAIN wal \subseteq Nat, IvL_Max, id < LastWalId,
         wal' = [i \in DOMAIN wal \ {id} |-> wal[i]]
  PROVE /\ DOMAIN wal' = DOMAIN wal \ {id}
        /\ \A i \in DOMAIN wal' : wal'[i] = wal[i]
        /\ LastWalId' = LastWalId
        /\ IvL_Max'
<1>1. /\ DOMAIN wal' = DOMAIN wal \ {id}
      /\ \A i \in DOMAIN wal' : wal'[i] = wal[i]
  OBVIOUS
<1>2. LastWalId \in DOMAIN wal /\ \A i \in DOMAIN wal : i <= LastWalId
  BY DEF IvL_Max
<1>3. LastWalId \in DOMAIN wal' /\ \A i \in DOMAIN wal' : i <= LastWalId
  BY <1>1, <1>2
<1>4. LastWalId' = LastWalId
  <2>1. Max(DOMAIN wal') = LastWalId BY <1>1, <1>3, TLP!SMTT("r30") DEF Max
  <2> QED BY <2>1, <1>3 DEF LastWalId
<1> QED BY <1>1, <1>3, <1>4 DEF IvL_Max

LEMMA IvLMAdd ==
  ASSUME NEW k \in Nat, k \notin DOMAIN manifest, NEW m,
         DOMAIN manifest \subseteq Nat, IvM_Dom,
         manifest' = IvAdd(manifest, k, m)
  PROVE /\ DOMAIN manifest' = DOMAIN manifest \cup {k}
        /\ manifest'[k] = m
        /\ \A i \in DOMAIN manifest : manifest'[i] = manifest[i]
        /\ LastManifestId' = IF k > LastManifestId THEN k ELSE LastManifestId
        /\ ReadLastManifest' = IF k > LastManifestId THEN m ELSE ReadLastManifest
        /\ IvM_Dom'
<1>1. /\ DOMAIN manifest' = DOMAIN manifest \cup {k}
      /\ manifest'[k] = m
      /\ \A i \in DOMAIN manifest : manifest'[i] = manifest[i]
  BY IvAddFacts
<1>2. LastManifestId \in DOMAIN manifest /\ \A i \in DOMAIN manifest : i <= LastManifestId
  BY DEF IvM_Dom
<1>3. CASE k > LastManifestId
  <2>1. Max(DOMAIN manifest') = k BY <1>1, <1>2, <1>3, TLP!SMTT("r30") DEF Max
  <2>2. LastManifestId' = k BY <2>1 DEF LastManifestId
  <2> QED BY <1>1, <2>2, <1>3, <1>2, TLP!SMTT("r30") DEF ReadLastManifest, IvM_Dom
<1>4. CASE ~(k > LastManifestId)
  <2>1. Max(DOMAIN manifest') = LastManifestId
    BY <1>1, <1>2, <1>4, TLP!SMTT("r30") DEF Max
  <2>2. LastManifestId' = LastManifestId BY <2>1 DEF LastManifestId
  <2>3. LastManifestId # k BY <1>2
  <2> QED BY <1>1, <2>2, <2>3, <1>4, <1>2, TLP!SMTT("r30") DEF ReadLastManifest, IvM_Dom
<1> QED BY <1>3, <1>4, <1>1

LEMMA IvLMDel ==
  ASSUME NEW k \in DOMAIN manifest, DOMAIN manifest \subseteq Nat, IvM_Dom, k # LastManifestId,
         manifest' = [i \in DOMAIN manifest \ {k} |-> manifest[i]]
  PROVE /\ DOMAIN manifest' = DOMAIN manifest \ {k}
        /\ \A i \in DOMAIN manifest' : manifest'[i] = manifest[i]
        /\ LastManifestId' = LastManifestId
        /\ ReadLastManifest' = ReadLastManifest
        /\ IvM_Dom'
<1>1. /\ DOMAIN manifest' = DOMAIN manifest \ {k}
      /\ \A i \in DOMAIN manifest' : manifest'[i] = manifest[i]
  OBVIOUS
<1>2. LastManifestId \in DOMAIN manifest' /\ \A i \in DOMAIN manifest' : i <= LastManifestId
  BY <1>1 DEF IvM_Dom
<1>3. LastManifestId' = LastManifestId
  <2>1. Max(DOMAIN manifest') = LastManifestId BY <1>1, <1>2, TLP!SMTT("r30") DEF Max
  <2> QED BY <2>1 DEF LastManifestId
<1> QED BY <1>1, <1>2, <1>3 DEF ReadLastManifest, IvM_Dom

LEMMA IvMMI ==
  ASSUME NEW gc, DOMAIN manifest \subseteq Nat, NEW g \in Nat, g >= 1, gcManifest[gc].id = g
  PROVE MaxManifestId(gc) \in Nat /\ MaxManifestId(gc) < g
<1>1. CASE ~\E id \in DOMAIN manifest : id < g
  BY <1>1 DEF MaxManifestId
<1>2. CASE \E id \in DOMAIN manifest : id < g
  <2> DEFINE S == {id \in DOMAIN manifest : id < g}
  <2>1. S \in SUBSET Int /\ S # {} /\ \A y \in S : g >= y
    BY <1>2
  <2>2. Max(S) \in S /\ \A y \in S : Max(S) >= y
    BY <2>1, FSE!MaxIntBounded, IvMaxBridge
  <2>3. \E id \in DOMAIN manifest :
          /\ id < gcManifest[gc].id
          /\ ~\E id1 \in DOMAIN manifest : id1 < gcManifest[gc].id /\ id1 > id
    BY <2>2
  <2> QED BY <2>3, <1>2 DEF MaxManifestId
<1> QED BY <1>1, <1>2

\* ---------------- history prefix lemmas ----------------

LEMMA IvHTyp == ASSUME NEW h \in Seq(HistoryEntryType)
               PROVE \A i \in 1..Len(h) : h[i].walId \in Nat /\ h[i].value \in Values
  BY DEF HistoryEntryType

LEMMA IvHPAppBoth ==
  ASSUME NEW md \in Seq(Values), NEW j \in Int, NEW h \in Seq(HistoryEntryType), NEW n \in Int,
         NEW v, IvHPh(md, j, h), Len(md) = Len(h), j <= n
  PROVE IvHPh(Append(md, v), n + 1, Append(h, [walId |-> n, value |-> v]))
<1> DEFINE e == [walId |-> n, value |-> v]
<1> DEFINE md2 == Append(md, v)
<1> DEFINE h2 == Append(h, e)
<1>1. Len(md2) = Len(md) + 1 /\ Len(h2) = Len(h) + 1 OBVIOUS
<1>2. \A i \in 1..Len(md) : md2[i] = md[i] /\ h2[i] = h[i] OBVIOUS
<1>3. md2[Len(md)+1] = v /\ h2[Len(h)+1] = e OBVIOUS
<1>4. \A i \in 1..Len(h) : h[i].walId \in Nat BY IvHTyp
<1>5. \A i \in 1..Len(md2) : md2[i] = h2[i].value /\ h2[i].walId < n + 1
  <2> SUFFICES ASSUME NEW i \in 1..Len(md2) PROVE md2[i] = h2[i].value /\ h2[i].walId < n + 1
    OBVIOUS
  <2>1. CASE i \in 1..Len(md)
    BY <2>1, <1>2, <1>4, TLP!SMTT("r30") DEF IvHPh
  <2>2. CASE i = Len(md) + 1
    BY <2>2, <1>3, TLP!SMTT("r30")
  <2> QED BY <2>1, <2>2, <1>1
<1> QED BY <1>1, <1>5, TLP!SMTT("r30") DEF IvHPh

LEMMA IvHPFull ==
  ASSUME NEW md \in Seq(Values), NEW j \in Int, NEW h \in Seq(HistoryEntryType),
         IvHPh(md, j, h), \A i \in 1..Len(h) : h[i].walId < j
  PROVE Len(md) = Len(h)
<1>1. \A i \in 1..Len(h) : h[i].walId \in Nat BY IvHTyp
<1>2. Len(md) <= Len(h) BY DEF IvHPh
<1> SUFFICES ASSUME Len(md) < Len(h) PROVE FALSE BY <1>2
<1>3. Len(md) + 1 \in (Len(md)+1)..Len(h) OBVIOUS
<1>4. h[Len(md)+1].walId >= j BY <1>3 DEF IvHPh
<1>5. h[Len(md)+1].walId < j BY <1>3
<1> QED BY <1>1, <1>3, <1>4, <1>5

LEMMA IvHPData ==
  ASSUME NEW md \in Seq(Values), NEW id \in Int, NEW h \in Seq(HistoryEntryType),
         IvHPh(md, id, h),
         \A i, k \in 1..Len(h) : i < k => h[i].walId < h[k].walId,
         NEW i0 \in 1..Len(h), h[i0].walId = id
  PROVE IvHPh(Append(md, h[i0].value), id + 1, h)
<1>0. \A i \in 1..Len(h) : h[i].walId \in Nat BY IvHTyp
<1>1. i0 = Len(md) + 1
  <2>1. ~(i0 <= Len(md)) BY <1>0 DEF IvHPh
  <2>2. ~(i0 > Len(md) + 1)
    <3> SUFFICES ASSUME i0 > Len(md) + 1 PROVE FALSE OBVIOUS
    <3>1. Len(md) + 1 \in 1..Len(h) BY DEF IvHPh
    <3>2. h[Len(md)+1].walId < h[i0].walId BY <3>1
    <3>3. h[Len(md)+1].walId >= id BY <3>1 DEF IvHPh
    <3> QED BY <3>2, <3>3, <3>1, <1>0
  <2> QED BY <2>1, <2>2
<1> DEFINE md2 == Append(md, h[i0].value)
<1>2. Len(md2) = Len(md) + 1 OBVIOUS
<1>3. \A i \in 1..Len(md) : md2[i] = md[i] OBVIOUS
<1>4. md2[Len(md)+1] = h[i0].value OBVIOUS
<1>5. Len(md2) <= Len(h) BY <1>1, <1>2
<1>6. \A i \in 1..Len(md2) : md2[i] = h[i].value /\ h[i].walId < id + 1
  <2> SUFFICES ASSUME NEW i \in 1..Len(md2) PROVE md2[i] = h[i].value /\ h[i].walId < id + 1
    OBVIOUS
  <2>1. CASE i \in 1..Len(md)
    BY <2>1, <1>3, <1>0, TLP!SMTT("r30") DEF IvHPh
  <2>2. CASE i = Len(md) + 1
    BY <2>2, <1>1, <1>4
  <2> QED BY <2>1, <2>2, <1>2
<1>7. \A i \in (Len(md2)+1)..Len(h) : h[i].walId >= id + 1
  <2> SUFFICES ASSUME NEW i \in (Len(md2)+1)..Len(h) PROVE h[i].walId >= id + 1
    OBVIOUS
  <2>1. i > i0 /\ i \in 1..Len(h) BY <1>1, <1>2
  <2>2. h[i0].walId < h[i].walId BY <2>1
  <2> QED BY <2>2, <2>1, <1>0
<1> QED BY <1>5, <1>6, <1>7 DEF IvHPh

LEMMA IvHPSkip ==
  ASSUME NEW md \in Seq(Values), NEW id \in Int, NEW h \in Seq(HistoryEntryType),
         IvHPh(md, id, h), \A i \in 1..Len(h) : h[i].walId # id
  PROVE IvHPh(md, id + 1, h)
<1>0. \A i \in 1..Len(h) : h[i].walId \in Nat BY IvHTyp
<1>1. \A i \in 1..Len(md) : md[i] = h[i].value /\ h[i].walId < id + 1
  BY <1>0 DEF IvHPh
<1>2. \A i \in (Len(md)+1)..Len(h) : h[i].walId >= id + 1
  <2> SUFFICES ASSUME NEW i \in (Len(md)+1)..Len(h) PROVE h[i].walId >= id + 1
    OBVIOUS
  <2>1. i \in 1..Len(h) /\ h[i].walId >= id BY DEF IvHPh
  <2> QED BY <2>1, <1>0
<1> QED BY <1>1, <1>2 DEF IvHPh

LEMMA IvHPAppH ==
  ASSUME NEW md \in Seq(Values), NEW j \in Int, NEW h \in Seq(HistoryEntryType), NEW n \in Int, NEW v,
         IvHPh(md, j, h), n >= j
  PROVE IvHPh(md, j, Append(h, [walId |-> n, value |-> v]))
  BY TLP!SMTT("r30") DEF IvHPh

LEMMA IvHPPrefix ==
  ASSUME NEW md \in Seq(Values), NEW j \in Int, NEW h \in Seq(HistoryEntryType), IvHPh(md, j, h)
  PROVE PrefixOf(md, h)
  BY DEF IvHPh, PrefixOf

LEMMA IvHPEmpty ==
  ASSUME NEW h \in Seq(HistoryEntryType), \A i \in 1..Len(h) : h[i].walId >= 1
  PROVE IvHPh(<<>>, 1, h)
  BY TLP!SMTT("r30") DEF IvHPh

\* ---------------- decomposition of actions that use @@ ----------------

IvM0 == [id |-> 1, writerEpoch |-> 0, replayAfterWalId |-> 1]
IvClaimMan(m) == [m EXCEPT !.id = m.id + 1, !.writerEpoch = @ + 1]
IvComMan(m, nx) == [m EXCEPT !.id = m.id + 1, !.replayAfterWalId = (nx - 1) + 1]

LEMMA IvInitDec ==
  ASSUME Init
  PROVE /\ manifest = IvAdd(<<>>, 0, IvM0)
        /\ wal = <<>>
        /\ snapshot = <<>>
        /\ boundary = [manifestId |-> 0, version |-> 0]
        /\ wState = [w \in Writers |-> IDLE]
        /\ wEpoch = [w \in Writers |-> 0]
        /\ wManifest = [w \in Writers |-> NIL]
        /\ wManifestLoad = [w \in Writers |-> [loaded  |-> FALSE,
                                               checked |-> FALSE,
                                               valid   |-> FALSE]]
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
  BY IvAddEq, TLP!Zenon DEF Init, IvM0

LEMMA IvClaimDec ==
  ASSUME NEW w \in Writers, ClaimEpoch(w)
  PROVE /\ wState[w] = CLAIM_EPOCH
        /\ \/ /\ wManifest[w].id + 1 \in DOMAIN manifest
              /\ wState' = [wState EXCEPT ![w] = IDLE]
              /\ manifest' = manifest
              /\ wManifest' = wManifest
           \/ /\ wManifest[w].id + 1 \notin DOMAIN manifest
              /\ manifest' = IvAdd(manifest, wManifest[w].id + 1, IvClaimMan(wManifest[w]))
              /\ wManifest' = [wManifest EXCEPT ![w] = IvClaimMan(wManifest[w])]
              /\ wState' = [wState EXCEPT ![w] = CHECK_BOUNDARY]
        /\ UNCHANGED <<gcVars, auxVars, wal, snapshot, boundary, wNextWalId,
                       wEpoch, wManifestLoad, wMachineData, wReplayId>>
  BY IvAddEq, TLP!Zenon DEF ClaimEpoch, IvClaimMan

LEMMA IvWFDec ==
  ASSUME NEW w \in Writers, WriteFenceWalEntry(w)
  PROVE /\ wState[w] = WRITE_FENCE
        /\ \/ /\ wNextWalId[w] \in DOMAIN wal
              /\ wState' = [wState EXCEPT ![w] = VALIDATE_BEFORE_RETRY]
              /\ wal' = wal
           \/ /\ wNextWalId[w] \notin DOMAIN wal
              /\ wal' = IvAdd(wal, wNextWalId[w], [kind |-> FENCE, epoch |-> wEpoch[w]])
              /\ wState' = [wState EXCEPT ![w] = VALIDATE_BEFORE_REPLAY]
        /\ UNCHANGED <<gcVars, auxVars, manifest, snapshot, boundary, wEpoch, wManifest,
                       wManifestLoad, wNextWalId, wMachineData, wReplayId>>
  BY IvAddEq, TLP!Zenon DEF WriteFenceWalEntry

LEMMA IvAppDec ==
  ASSUME NEW w \in Writers, NEW v \in Values, AppendEntryToWAL(w, v)
  PROVE /\ wState[w] = READY
        /\ v \notin auxUsedValues
        /\ \/ /\ wNextWalId[w] \in DOMAIN wal
              /\ wState' = [wState EXCEPT ![w] = FENCED]
              /\ UNCHANGED <<wal, wNextWalId, wMachineData, auxUsedValues, auxWrittenEntries>>
           \/ /\ wNextWalId[w] \notin DOMAIN wal
              /\ wal' = IvAdd(wal, wNextWalId[w], [kind |-> DATA, epoch |-> wEpoch[w], value |-> v])
              /\ wNextWalId' = [wNextWalId EXCEPT ![w] = @ + 1]
              /\ wMachineData' = [wMachineData EXCEPT ![w] = Append(@, v)]
              /\ auxUsedValues' = auxUsedValues \union {v}
              /\ auxWrittenEntries' = Append(auxWrittenEntries, [walId |-> wNextWalId[w],
                                                                 value |-> v])
              /\ wState' = wState
        /\ UNCHANGED <<gcVars, manifest, snapshot, boundary,
                       wEpoch, wManifest, wManifestLoad, wReplayId>>
  BY IvAddEq, TLP!Zenon DEF AppendEntryToWAL

LEMMA IvWSDec ==
  ASSUME NEW w \in Writers, WriteSnapshot(w)
  PROVE /\ wState[w] = READY
        /\ wMachineData[w] # <<>>
        /\ wNextWalId[w] - 1 >= wManifest[w].replayAfterWalId - 1
        /\ wNextWalId[w] - 1 \notin DOMAIN snapshot
        /\ snapshot' = IvAdd(snapshot, wNextWalId[w] - 1, wMachineData[w])
        /\ wState' = [wState EXCEPT ![w] = COMMIT_SNAPSHOT]
        /\ UNCHANGED <<gcVars, auxVars, wal, manifest, boundary, wEpoch, wManifest,
                       wManifestLoad, wNextWalId, wMachineData, wReplayId>>
  BY IvAddEq, TLP!Zenon DEF WriteSnapshot

LEMMA IvComDec ==
  ASSUME NEW w \in Writers, CommitSnapshot(w)
  PROVE /\ wState[w] = COMMIT_SNAPSHOT
        /\ \/ /\ wManifest[w].id + 1 \in DOMAIN manifest
              /\ wState' = [wState EXCEPT ![w] = FENCED]
              /\ manifest' = manifest
              /\ wManifest' = wManifest
           \/ /\ wManifest[w].id + 1 \notin DOMAIN manifest
              /\ manifest' = IvAdd(manifest, wManifest[w].id + 1,
                                   IvComMan(wManifest[w], wNextWalId[w]))
              /\ wManifest' = [wManifest EXCEPT ![w] = IvComMan(wManifest[w], wNextWalId[w])]
              /\ wState' = [wState EXCEPT ![w] = READY]
        /\ UNCHANGED <<gcVars, auxVars, wal, snapshot, boundary, wManifestLoad,
                       wEpoch, wNextWalId, wMachineData, wReplayId>>
  BY IvAddEq, TLP!Zenon DEF CommitSnapshot, IvComMan

\* ---------------- frame helpers ----------------

LEMMA IvRLMUnch ==
  ASSUME manifest' = manifest
  PROVE ReadLastManifest' = ReadLastManifest /\ LastManifestId' = LastManifestId
  BY DEF ReadLastManifest, LastManifestId

LEMMA IvLWUnch ==
  ASSUME wal' = wal
  PROVE LastWalId' = LastWalId
  BY DEF LastWalId

\* ---------------- initial states ----------------

LEMMA IvInitInv == Init => IvInv
<1> SUFFICES ASSUME Init PROVE IvInv OBVIOUS
<1>1. /\ manifest = IvAdd(<<>>, 0, IvM0)
      /\ wal = <<>>
      /\ snapshot = <<>>
      /\ boundary = [manifestId |-> 0, version |-> 0]
      /\ wState = [w \in Writers |-> IDLE]
      /\ wEpoch = [w \in Writers |-> 0]
      /\ wManifest = [w \in Writers |-> NIL]
      /\ wManifestLoad = [w \in Writers |-> [loaded  |-> FALSE,
                                             checked |-> FALSE,
                                             valid   |-> FALSE]]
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
  BY IvInitDec
<1>2. DOMAIN manifest = {0} /\ manifest[0] = IvM0
  <2>1. DOMAIN <<>> = {} OBVIOUS
  <2> QED BY <1>1, <2>1, IvAddFacts
<1>3. LastManifestId = 0 /\ ReadLastManifest = IvM0
  <2>1. Max(DOMAIN manifest) = 0 BY <1>2, IvMaxChar
  <2> QED BY <2>1, <1>2 DEF LastManifestId, ReadLastManifest
<1>4. LastWalId = 0 BY <1>1 DEF LastWalId
<1>5. TypeOK
  BY <1>1, <1>2, TLP!SMTT("r30")
  DEF TypeOK, IvM0, ManifestType, BoundaryType, MachineDataType, HistoryEntryType
<1>6. IvManInv
  BY <1>1, <1>2, <1>3, TLP!SMTT("r30")
  DEF IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep, IvM0
<1>7. IvWalInv
  BY <1>1, <1>3, <1>4, TLP!SMTT("r30")
  DEF IvWalInv, IvL_Max, IvL_Rep, IvL_NH, IvL_HRange, IvL_HInc, IvL_DH, IvL_WH, IvL_Snap, IvM0
<1>8. \A gc \in GarbageCollectors : IvGcInv(gc)
  BY <1>1, <1>4, IvDist1, IvDist2, IvDist3, IvDist4, TLP!SMTT("r30")
  DEF IvGcInv, IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS, IvG_DelS, IvG_LwS
<1>9. \A w \in Writers : ~IvOwn(w) /\ ~IvLivePost(w) /\ ~IvLivePre(w)
  BY <1>1, <1>3, IvDist1, IvDist2, IvDist3, IvDist4, TLP!SMTT("r30")
  DEF IvOwn, IvOwnS, IvLivePost, IvLivePostS, IvLivePre, IvLivePreS, IvActive
<1>10. \A w \in Writers : IvWInv(w)
  <2> SUFFICES ASSUME NEW w \in Writers PROVE IvWInv(w) OBVIOUS
  <2>1. ~IvOwnS(IDLE, NIL, 0, IvM0) BY <1>9, <1>1, <1>3 DEF IvOwn
  <2>2. ~IvLivePostS(IDLE, NIL, 0, IvResetLoad, IvM0)
    BY <1>9, <1>1, <1>3 DEF IvLivePost, IvResetLoad
  <2>3. IvWInvS(IDLE, 0, NIL, IvResetLoad, 1, <<>>, 0, IvM0, 0, 0, <<>>, <<>>, <<>>)
    BY <2>1, <2>2, IvDist1, IvDist2, IvDist3, IvDist4, TLP!SMTT("r30")
    DEF IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS,
        IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS,
        IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS,
        IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad
  <2> QED BY <2>3, <1>1, <1>3, <1>4 DEF IvWInv, IvResetLoad
<1>11. IvPairInv
  BY <1>9, <1>3, TLP!SMTT("r30") DEF IvPairInv, IvP_Uniq, IvP_Pre, IvP_Post, IvP_Ex, IvM0
<1> QED BY <1>5, <1>6, <1>7, <1>8, <1>10, <1>11 DEF IvInv

\* ---------------- basic consequences of the invariant ----------------

IvBasicC ==
        /\ TypeOK
        /\ IvManInv /\ IvWalInv /\ IvPairInv
        /\ \A gc \in GarbageCollectors : IvGcInv(gc)
        /\ \A u \in Writers : IvWInv(u)
        /\ DOMAIN manifest \subseteq Nat
        /\ DOMAIN wal \subseteq Nat
        /\ DOMAIN snapshot \subseteq Nat
        /\ LastManifestId \in DOMAIN manifest
        /\ \A k \in DOMAIN manifest : k <= LastManifestId
        /\ ReadLastManifest = manifest[LastManifestId]
        /\ ReadLastManifest \in ManifestType
        /\ ReadLastManifest.id >= 1
        /\ \A k \in DOMAIN manifest : k <= ReadLastManifest.id
        /\ LastManifestId >= 2 => ReadLastManifest.id = LastManifestId
        /\ LastManifestId < 2 => (LastManifestId = 0 /\ ReadLastManifest.id = 1)
        /\ LastWalId \in Nat
        /\ \A i \in DOMAIN wal : i <= LastWalId
        /\ boundary \in BoundaryType
        /\ boundary.manifestId < ReadLastManifest.id
        /\ ReadLastManifest.replayAfterWalId >= 1
        /\ ReadLastManifest.replayAfterWalId <= LastWalId + 1
        /\ auxWrittenEntries \in Seq(HistoryEntryType)

LEMMA IvBasic == IvInv => IvBasicC
<1> SUFFICES ASSUME IvInv PROVE IvBasicC OBVIOUS
<1> USE DEF IvBasicC
<1>1. TypeOK /\ IvManInv /\ IvWalInv BY DEF IvInv
<1>2. DOMAIN manifest \subseteq Nat /\ DOMAIN wal \subseteq Nat /\ DOMAIN snapshot \subseteq Nat
  BY <1>1 DEF TypeOK
<1>3. /\ LastManifestId \in DOMAIN manifest
      /\ \A k \in DOMAIN manifest : k <= LastManifestId
      /\ ReadLastManifest = manifest[LastManifestId]
      /\ ReadLastManifest \in ManifestType
  BY <1>1 DEF IvManInv, IvM_Dom, ReadLastManifest, TypeOK
<1>4. /\ LastManifestId >= 2 => ReadLastManifest.id = LastManifestId
      /\ LastManifestId < 2 => (LastManifestId = 0 /\ ReadLastManifest.id = 1)
  <2>1. LastManifestId \in Nat BY <1>2, <1>3
  <2>2. \/ LastManifestId = 0 /\ manifest[LastManifestId].id = 1
        \/ LastManifestId >= 2 /\ manifest[LastManifestId].id = LastManifestId
    BY <1>1, <1>3 DEF IvManInv, IvM_Key
  <2> QED BY <2>1, <2>2, <1>3, TLP!SMTT("r30")
<1>5. ReadLastManifest.id >= 1 /\ \A k \in DOMAIN manifest : k <= ReadLastManifest.id
  BY <1>2, <1>3, <1>4, TLP!SMTT("r30") DEF ManifestType
<1>6. LastWalId \in Nat /\ \A i \in DOMAIN wal : i <= LastWalId
  BY <1>1, <1>2 DEF IvWalInv, IvL_Max, LastWalId
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6
        DEF IvInv, TypeOK, IvManInv, IvM_Bnd, IvM_Rep, IvWalInv, IvL_Rep

IvWFactsC(w) ==
        /\ wState[w] \in IvWStates
        /\ wEpoch[w] \in Nat
        /\ wManifest[w] \in ManifestType \cup {NIL}
        /\ wManifestLoad[w] \in IvLdType
        /\ wNextWalId[w] \in Nat
        /\ wMachineData[w] \in Seq(Values)
        /\ wReplayId[w] \in Nat
        /\ IvWInvS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                   wMachineData[w], wReplayId[w], ReadLastManifest, LastWalId,
                   boundary.manifestId, wal, snapshot, auxWrittenEntries)

LEMMA IvWFacts == ASSUME IvInv, NEW w \in Writers PROVE IvWFactsC(w)
  BY DEF IvWFactsC, IvInv, TypeOK, IvWInv, MachineDataType, IvWStates, IvLdType

\* ---------------- generic step lemmas ----------------

LEMMA IvWMonoSnap0 ==
  ASSUME NEW st, NEW ep, NEW man, NEW ld, NEW nx, NEW md, NEW rid, NEW lm, NEW lw, NEW bmid,
         NEW wl, NEW sn, NEW sn2, NEW hist,
         \A k \in DOMAIN sn : k \in DOMAIN sn2 /\ sn2[k] = sn[k],
         IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl, sn, hist)
  PROVE IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl, sn2, hist)
  BY DEF IvWInvS, IvO_CommitS


LEMMA IvLocalStep ==
  ASSUME IvInv, NEW w \in Writers, TypeOK', IvGUnch,
         \A u \in Writers \ {w} : IvWLoc(u),
         IvWInvP(w), IvLocCondP(w)
  PROVE IvInv'
<1>0. /\ manifest' = manifest /\ boundary' = boundary /\ wal' = wal /\ snapshot' = snapshot
      /\ gcType' = gcType /\ gcState' = gcState /\ gcLastWalId' = gcLastWalId
      /\ gcBoundary' = gcBoundary /\ gcManifest' = gcManifest
      /\ auxUsedValues' = auxUsedValues /\ auxWrittenEntries' = auxWrittenEntries
  BY DEF IvGUnch
<1>00. IvWInvS(wState'[w], wEpoch'[w], wManifest'[w], wManifestLoad'[w], wNextWalId'[w],
                 wMachineData'[w], wReplayId'[w], ReadLastManifest, LastWalId,
                 boundary.manifestId, wal, snapshot, auxWrittenEntries)
       /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                    wState'[w], wEpoch'[w], wManifest'[w], wManifestLoad'[w], wNextWalId'[w],
                    ReadLastManifest, LastWalId, boundary.manifestId)
  BY DEF IvWInvP, IvLocCondP
<1>1. ReadLastManifest' = ReadLastManifest /\ LastManifestId' = LastManifestId BY <1>0, IvRLMUnch
<1>2. LastWalId' = LastWalId BY <1>0, IvLWUnch
<1>a. IvWInv(w)' BY <1>0, <1>00, <1>1, <1>2 DEF IvWInv
<1>b. IvOwn(w)' <=> IvOwn(w) BY <1>00, <1>1 DEF IvLocCondS, IvOwn
<1>c. (IvLivePre(w)' /\ ~IvOwn(w)) => (IvLivePre(w) /\ IvNext(w)' = IvNext(w))
  BY <1>0, <1>00, <1>1 DEF IvLocCondS, IvOwn, IvLivePre, IvNext
<1>d. (IvLivePost(w)' /\ IvNext(w)' = LastWalId + 1) =>
            (IvLivePost(w) /\ IvNext(w) = LastWalId + 1)
  BY <1>0, <1>00, <1>1 DEF IvLocCondS, IvLivePost, IvNext
<1>e. (IvOwn(w) /\ wState'[w] \in IvPost) => wState[w] \in IvPost
  BY <1>00, <1>1 DEF IvLocCondS, IvOwn
<1>3. IvManInv'
  BY <1>0, <1>1 DEF IvInv, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep
<1>4. IvWalInv'
  BY <1>0, <1>1, <1>2
  DEF IvInv, IvWalInv, IvL_Max, IvL_Rep, IvL_NH, IvL_HRange, IvL_HInc, IvL_DH, IvL_WH, IvL_Snap
<1>5. \A gc \in GarbageCollectors : IvGcInv(gc)'
  BY <1>0, <1>1, <1>2 DEF IvInv, IvGcInv
<1>6. \A u \in Writers : IvWInv(u)'
  <2> SUFFICES ASSUME NEW u \in Writers, u # w PROVE IvWInv(u)' BY <1>a
  <2>1. IvWLoc(u) OBVIOUS
  <2> QED BY <2>1, <1>0, <1>1, <1>2 DEF IvInv, IvWInv, IvWLoc
<1>7. \A u \in Writers \ {w} : /\ IvOwn(u)' = IvOwn(u)
                               /\ IvLivePre(u)' = IvLivePre(u)
                               /\ IvLivePost(u)' = IvLivePost(u)
                               /\ IvNext(u)' = IvNext(u)
                               /\ wState'[u] = wState[u]
  BY <1>0, <1>1 DEF IvWLoc, IvOwn, IvLivePre, IvLivePost, IvNext
<1>8. IvP_Uniq'
  <2> SUFFICES ASSUME NEW w1 \in Writers, NEW w2 \in Writers, IvOwn(w1)', IvOwn(w2)'
               PROVE w1 = w2
    BY DEF IvP_Uniq
  <2>1. IvOwn(w1) /\ IvOwn(w2) BY <1>7, <1>b
  <2> QED BY <2>1 DEF IvInv, IvPairInv, IvP_Uniq
<1>9. IvP_Pre'
  <2> SUFFICES ASSUME NEW u \in Writers, NEW o \in Writers,
                      IvLivePre(u)', ~IvOwn(u)', IvOwn(o)', wState'[o] \in IvPost
               PROVE IvNext(u)' <= LastWalId'
    BY DEF IvP_Pre
  <2>1. IvOwn(o) /\ wState[o] \in IvPost BY <1>7, <1>b, <1>e
  <2>2. ~IvOwn(u) BY <1>7, <1>b
  <2>3. IvLivePre(u) /\ IvNext(u)' = IvNext(u) BY <2>2, <1>7, <1>c
  <2> QED BY <2>1, <2>2, <2>3, <1>2 DEF IvInv, IvPairInv, IvP_Pre
<1>10. IvP_Post'
  <2> SUFFICES ASSUME NEW w1 \in Writers, NEW w2 \in Writers,
                      IvLivePost(w1)', IvLivePost(w2)',
                      IvNext(w1)' = LastWalId' + 1, IvNext(w2)' = LastWalId' + 1
               PROVE w1 = w2
    BY DEF IvP_Post
  <2>1. IvLivePost(w1) /\ IvNext(w1) = LastWalId + 1 BY <1>2, <1>7, <1>d
  <2>2. IvLivePost(w2) /\ IvNext(w2) = LastWalId + 1 BY <1>2, <1>7, <1>d
  <2> QED BY <2>1, <2>2 DEF IvInv, IvPairInv, IvP_Post
<1>11. IvP_Ex'
  <2> SUFFICES ASSUME ReadLastManifest'.writerEpoch >= 1 PROVE \E x \in Writers : IvOwn(x)'
    BY DEF IvP_Ex
  <2>1. PICK o \in Writers : IvOwn(o) BY <1>1 DEF IvP_Ex, IvInv, IvPairInv
  <2> QED BY <2>1, <1>7, <1>b
<1> QED BY <1>3, <1>4, <1>5, <1>6, <1>8, <1>9, <1>10, <1>11 DEF IvInv, IvPairInv

LEMMA IvLocalStepM ==
  ASSUME IvInv, NEW w \in Writers, TypeOK', IvGUnchM, ReadLastManifest' = ReadLastManifest, IvManInv',
         \A u \in Writers \ {w} : IvWLoc(u),
         IvWInvP(w), IvLocCondP(w)
  PROVE IvInv'
<1>0. /\ boundary' = boundary /\ wal' = wal /\ snapshot' = snapshot
      /\ gcType' = gcType /\ gcState' = gcState /\ gcLastWalId' = gcLastWalId
      /\ gcBoundary' = gcBoundary /\ gcManifest' = gcManifest
      /\ auxUsedValues' = auxUsedValues /\ auxWrittenEntries' = auxWrittenEntries
  BY DEF IvGUnchM
<1>00. IvWInvS(wState'[w], wEpoch'[w], wManifest'[w], wManifestLoad'[w], wNextWalId'[w],
                 wMachineData'[w], wReplayId'[w], ReadLastManifest, LastWalId,
                 boundary.manifestId, wal, snapshot, auxWrittenEntries)
       /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                    wState'[w], wEpoch'[w], wManifest'[w], wManifestLoad'[w], wNextWalId'[w],
                    ReadLastManifest, LastWalId, boundary.manifestId)
  BY DEF IvWInvP, IvLocCondP
<1>1. ReadLastManifest' = ReadLastManifest OBVIOUS
<1>2. LastWalId' = LastWalId BY <1>0, IvLWUnch
<1>a. IvWInv(w)' BY <1>0, <1>00, <1>1, <1>2 DEF IvWInv
<1>b. IvOwn(w)' <=> IvOwn(w) BY <1>00, <1>1 DEF IvLocCondS, IvOwn
<1>c. (IvLivePre(w)' /\ ~IvOwn(w)) => (IvLivePre(w) /\ IvNext(w)' = IvNext(w))
  BY <1>0, <1>00, <1>1 DEF IvLocCondS, IvOwn, IvLivePre, IvNext
<1>d. (IvLivePost(w)' /\ IvNext(w)' = LastWalId + 1) =>
            (IvLivePost(w) /\ IvNext(w) = LastWalId + 1)
  BY <1>0, <1>00, <1>1 DEF IvLocCondS, IvLivePost, IvNext
<1>e. (IvOwn(w) /\ wState'[w] \in IvPost) => wState[w] \in IvPost
  BY <1>00, <1>1 DEF IvLocCondS, IvOwn
<1>3. IvManInv' OBVIOUS
<1>4. IvWalInv'
  BY <1>0, <1>1, <1>2
  DEF IvInv, IvWalInv, IvL_Max, IvL_Rep, IvL_NH, IvL_HRange, IvL_HInc, IvL_DH, IvL_WH, IvL_Snap
<1>5. \A gc \in GarbageCollectors : IvGcInv(gc)'
  BY <1>0, <1>1, <1>2 DEF IvInv, IvGcInv
<1>6. \A u \in Writers : IvWInv(u)'
  <2> SUFFICES ASSUME NEW u \in Writers, u # w PROVE IvWInv(u)' BY <1>a
  <2>1. IvWLoc(u) OBVIOUS
  <2> QED BY <2>1, <1>0, <1>1, <1>2 DEF IvInv, IvWInv, IvWLoc
<1>7. \A u \in Writers \ {w} : /\ IvOwn(u)' = IvOwn(u)
                               /\ IvLivePre(u)' = IvLivePre(u)
                               /\ IvLivePost(u)' = IvLivePost(u)
                               /\ IvNext(u)' = IvNext(u)
                               /\ wState'[u] = wState[u]
  BY <1>0, <1>1 DEF IvWLoc, IvOwn, IvLivePre, IvLivePost, IvNext
<1>8. IvP_Uniq'
  <2> SUFFICES ASSUME NEW w1 \in Writers, NEW w2 \in Writers, IvOwn(w1)', IvOwn(w2)'
               PROVE w1 = w2
    BY DEF IvP_Uniq
  <2>1. IvOwn(w1) /\ IvOwn(w2) BY <1>7, <1>b
  <2> QED BY <2>1 DEF IvInv, IvPairInv, IvP_Uniq
<1>9. IvP_Pre'
  <2> SUFFICES ASSUME NEW u \in Writers, NEW o \in Writers,
                      IvLivePre(u)', ~IvOwn(u)', IvOwn(o)', wState'[o] \in IvPost
               PROVE IvNext(u)' <= LastWalId'
    BY DEF IvP_Pre
  <2>1. IvOwn(o) /\ wState[o] \in IvPost BY <1>7, <1>b, <1>e
  <2>2. ~IvOwn(u) BY <1>7, <1>b
  <2>3. IvLivePre(u) /\ IvNext(u)' = IvNext(u) BY <2>2, <1>7, <1>c
  <2> QED BY <2>1, <2>2, <2>3, <1>2 DEF IvInv, IvPairInv, IvP_Pre
<1>10. IvP_Post'
  <2> SUFFICES ASSUME NEW w1 \in Writers, NEW w2 \in Writers,
                      IvLivePost(w1)', IvLivePost(w2)',
                      IvNext(w1)' = LastWalId' + 1, IvNext(w2)' = LastWalId' + 1
               PROVE w1 = w2
    BY DEF IvP_Post
  <2>1. IvLivePost(w1) /\ IvNext(w1) = LastWalId + 1 BY <1>2, <1>7, <1>d
  <2>2. IvLivePost(w2) /\ IvNext(w2) = LastWalId + 1 BY <1>2, <1>7, <1>d
  <2> QED BY <2>1, <2>2 DEF IvInv, IvPairInv, IvP_Post
<1>11. IvP_Ex'
  <2> SUFFICES ASSUME ReadLastManifest'.writerEpoch >= 1 PROVE \E x \in Writers : IvOwn(x)'
    BY DEF IvP_Ex
  <2>1. PICK o \in Writers : IvOwn(o) BY <1>1 DEF IvP_Ex, IvInv, IvPairInv
  <2> QED BY <2>1, <1>7, <1>b
<1> QED BY <1>3, <1>4, <1>5, <1>6, <1>8, <1>9, <1>10, <1>11 DEF IvInv, IvPairInv

LEMMA IvLocalStepSnap ==
  ASSUME IvInv, NEW w \in Writers, TypeOK', IvGUnchSn,
         \A k \in DOMAIN snapshot : k \in DOMAIN snapshot' /\ snapshot'[k] = snapshot[k],
         \A u \in Writers \ {w} : IvWLoc(u),
         IvWInvPS(w), IvLocCondP(w)
  PROVE IvInv'
<1>0. /\ manifest' = manifest /\ boundary' = boundary /\ wal' = wal
      /\ gcType' = gcType /\ gcState' = gcState /\ gcLastWalId' = gcLastWalId
      /\ gcBoundary' = gcBoundary /\ gcManifest' = gcManifest
      /\ auxUsedValues' = auxUsedValues /\ auxWrittenEntries' = auxWrittenEntries
  BY DEF IvGUnchSn
<1>00. IvWInvS(wState'[w], wEpoch'[w], wManifest'[w], wManifestLoad'[w], wNextWalId'[w],
                 wMachineData'[w], wReplayId'[w], ReadLastManifest, LastWalId,
                 boundary.manifestId, wal, snapshot', auxWrittenEntries)
       /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                    wState'[w], wEpoch'[w], wManifest'[w], wManifestLoad'[w], wNextWalId'[w],
                    ReadLastManifest, LastWalId, boundary.manifestId)
  BY DEF IvWInvPS, IvLocCondP
<1>1. ReadLastManifest' = ReadLastManifest /\ LastManifestId' = LastManifestId BY <1>0, IvRLMUnch
<1>2. LastWalId' = LastWalId BY <1>0, IvLWUnch
<1>a. IvWInv(w)' BY <1>0, <1>00, <1>1, <1>2 DEF IvWInv
<1>b. IvOwn(w)' <=> IvOwn(w) BY <1>00, <1>1 DEF IvLocCondS, IvOwn
<1>c. (IvLivePre(w)' /\ ~IvOwn(w)) => (IvLivePre(w) /\ IvNext(w)' = IvNext(w))
  BY <1>0, <1>00, <1>1 DEF IvLocCondS, IvOwn, IvLivePre, IvNext
<1>d. (IvLivePost(w)' /\ IvNext(w)' = LastWalId + 1) =>
            (IvLivePost(w) /\ IvNext(w) = LastWalId + 1)
  BY <1>0, <1>00, <1>1 DEF IvLocCondS, IvLivePost, IvNext
<1>e. (IvOwn(w) /\ wState'[w] \in IvPost) => wState[w] \in IvPost
  BY <1>00, <1>1 DEF IvLocCondS, IvOwn
<1>3. IvManInv'
  BY <1>0, <1>1 DEF IvInv, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep
<1>4. IvWalInv'
  <2>1. IvL_Max' /\ IvL_Rep' /\ IvL_NH' /\ IvL_HRange' /\ IvL_HInc' /\ IvL_DH' /\ IvL_WH'
    BY <1>0, <1>1, <1>2
    DEF IvInv, IvWalInv, IvL_Max, IvL_Rep, IvL_NH, IvL_HRange, IvL_HInc, IvL_DH, IvL_WH
  <2>2. IvL_Snap' BY <1>0, <1>1, <1>2 DEF IvInv, IvWalInv, IvL_Snap
  <2> QED BY <2>1, <2>2 DEF IvWalInv
<1>5. \A gc \in GarbageCollectors : IvGcInv(gc)'
  BY <1>0, <1>1, <1>2 DEF IvInv, IvGcInv
<1>6. \A u \in Writers : IvWInv(u)'
  <2> SUFFICES ASSUME NEW u \in Writers, u # w PROVE IvWInv(u)' BY <1>a
  <2>1. IvWLoc(u) OBVIOUS
  <2>2. IvWFactsC(u) BY IvWFacts
  <2>3. IvBasicC BY IvBasic
  <2>4. IvWInvS(wState[u], wEpoch[u], wManifest[u], wManifestLoad[u], wNextWalId[u],
                wMachineData[u], wReplayId[u], ReadLastManifest, LastWalId,
                boundary.manifestId, wal, snapshot', auxWrittenEntries)
    BY <2>2, <2>3, IvWMonoSnap0 DEF IvWFactsC, IvBasicC
  <2> QED BY <2>1, <2>4, <1>0, <1>1, <1>2 DEF IvWInv, IvWLoc
<1>7. \A u \in Writers \ {w} : /\ IvOwn(u)' = IvOwn(u)
                               /\ IvLivePre(u)' = IvLivePre(u)
                               /\ IvLivePost(u)' = IvLivePost(u)
                               /\ IvNext(u)' = IvNext(u)
                               /\ wState'[u] = wState[u]
  BY <1>0, <1>1 DEF IvWLoc, IvOwn, IvLivePre, IvLivePost, IvNext
<1>8. IvP_Uniq'
  <2> SUFFICES ASSUME NEW w1 \in Writers, NEW w2 \in Writers, IvOwn(w1)', IvOwn(w2)'
               PROVE w1 = w2
    BY DEF IvP_Uniq
  <2>1. IvOwn(w1) /\ IvOwn(w2) BY <1>7, <1>b
  <2> QED BY <2>1 DEF IvInv, IvPairInv, IvP_Uniq
<1>9. IvP_Pre'
  <2> SUFFICES ASSUME NEW u \in Writers, NEW o \in Writers,
                      IvLivePre(u)', ~IvOwn(u)', IvOwn(o)', wState'[o] \in IvPost
               PROVE IvNext(u)' <= LastWalId'
    BY DEF IvP_Pre
  <2>1. IvOwn(o) /\ wState[o] \in IvPost BY <1>7, <1>b, <1>e
  <2>2. ~IvOwn(u) BY <1>7, <1>b
  <2>3. IvLivePre(u) /\ IvNext(u)' = IvNext(u) BY <2>2, <1>7, <1>c
  <2> QED BY <2>1, <2>2, <2>3, <1>2 DEF IvInv, IvPairInv, IvP_Pre
<1>10. IvP_Post'
  <2> SUFFICES ASSUME NEW w1 \in Writers, NEW w2 \in Writers,
                      IvLivePost(w1)', IvLivePost(w2)',
                      IvNext(w1)' = LastWalId' + 1, IvNext(w2)' = LastWalId' + 1
               PROVE w1 = w2
    BY DEF IvP_Post
  <2>1. IvLivePost(w1) /\ IvNext(w1) = LastWalId + 1 BY <1>2, <1>7, <1>d
  <2>2. IvLivePost(w2) /\ IvNext(w2) = LastWalId + 1 BY <1>2, <1>7, <1>d
  <2> QED BY <2>1, <2>2 DEF IvInv, IvPairInv, IvP_Post
<1>11. IvP_Ex'
  <2> SUFFICES ASSUME ReadLastManifest'.writerEpoch >= 1 PROVE \E x \in Writers : IvOwn(x)'
    BY DEF IvP_Ex
  <2>1. PICK o \in Writers : IvOwn(o) BY <1>1 DEF IvP_Ex, IvInv, IvPairInv
  <2> QED BY <2>1, <1>7, <1>b
<1> QED BY <1>3, <1>4, <1>5, <1>6, <1>8, <1>9, <1>10, <1>11 DEF IvInv, IvPairInv

IvGFactsC(gc) ==
        /\ gcState[gc] \in IvGStates
        /\ gcType[gc] \in {MANIFEST_GC, WAL_GC, NIL}
        /\ gcLastWalId[gc] \in Nat
        /\ gcBoundary[gc] \in BoundaryType \cup {NIL}
        /\ gcManifest[gc] \in ManifestType \cup {NIL}
        /\ IvGcInvS(gcState[gc], gcType[gc], gcLastWalId[gc], gcBoundary[gc], gcManifest[gc],
                    ReadLastManifest, boundary, LastWalId)

LEMMA IvGFacts == ASSUME IvInv, NEW gc \in GarbageCollectors PROVE IvGFactsC(gc)
  BY DEF IvGFactsC, IvInv, TypeOK, IvGcInv, IvGStates

LEMMA IvGcLocalStep ==
  ASSUME IvInv, NEW gc \in GarbageCollectors, TypeOK', IvGcUnch,
         \A g \in GarbageCollectors \ {gc} : IvGLoc(g),
         IvGcInvS(gcState'[gc], gcType'[gc], gcLastWalId'[gc], gcBoundary'[gc], gcManifest'[gc],
                  ReadLastManifest, boundary, LastWalId)
  PROVE IvInv'
<1>0. /\ manifest' = manifest /\ boundary' = boundary /\ wal' = wal /\ snapshot' = snapshot
      /\ wState' = wState /\ wEpoch' = wEpoch /\ wManifest' = wManifest
      /\ wManifestLoad' = wManifestLoad /\ wNextWalId' = wNextWalId
      /\ wMachineData' = wMachineData /\ wReplayId' = wReplayId
      /\ auxUsedValues' = auxUsedValues /\ auxWrittenEntries' = auxWrittenEntries
  BY DEF IvGcUnch
<1>1. ReadLastManifest' = ReadLastManifest /\ LastManifestId' = LastManifestId BY <1>0, IvRLMUnch
<1>2. LastWalId' = LastWalId BY <1>0, IvLWUnch
<1>3. IvManInv'
  BY <1>0, <1>1 DEF IvInv, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep
<1>4. IvWalInv'
  BY <1>0, <1>1, <1>2
  DEF IvInv, IvWalInv, IvL_Max, IvL_Rep, IvL_NH, IvL_HRange, IvL_HInc, IvL_DH, IvL_WH, IvL_Snap
<1>5. \A g \in GarbageCollectors : IvGcInv(g)'
  <2> SUFFICES ASSUME NEW g \in GarbageCollectors PROVE IvGcInv(g)' OBVIOUS
  <2>1. CASE g = gc BY <2>1, <1>0, <1>1, <1>2 DEF IvGcInv
  <2>2. CASE g # gc
    <3>1. IvGLoc(g) BY <2>2
    <3> QED BY <3>1, <1>0, <1>1, <1>2 DEF IvInv, IvGcInv, IvGLoc
  <2> QED BY <2>1, <2>2
<1>6. \A u \in Writers : IvWInv(u)'
  BY <1>0, <1>1, <1>2 DEF IvInv, IvWInv
<1>7. \A u \in Writers : /\ IvOwn(u)' = IvOwn(u)
                         /\ IvLivePre(u)' = IvLivePre(u)
                         /\ IvLivePost(u)' = IvLivePost(u)
                         /\ IvNext(u)' = IvNext(u)
  BY <1>0, <1>1 DEF IvOwn, IvLivePre, IvLivePost, IvNext
<1>8. IvPairInv'
  BY <1>0, <1>1, <1>2, <1>7 DEF IvInv, IvPairInv, IvP_Uniq, IvP_Pre, IvP_Post, IvP_Ex
<1> QED BY <1>3, <1>4, <1>5, <1>6, <1>8 DEF IvInv

\* ---------------- writer-local actions ----------------

LEMMA IvPassWP ==
  ASSUME IvInv, NEW w \in Writers, ~DoRefresh(w), wManifestLoad[w].valid,
         wEpoch[w] = wManifest[w].writerEpoch
  PROVE IvWillPassS(wManifest[w], wEpoch[w], wManifestLoad[w], ReadLastManifest)
<1>0b. IvWFactsC(w) BY IvWFacts
<1> QED BY <1>0b, TLP!SMTT("r30") DEF IvWFactsC, IvLdType, DoRefresh, NeedsManifestLoad, IvWillPassS

LEMMA IvRefreshStep ==
  ASSUME IvInv, NEW w \in Writers, wState[w] \in IvValidate \cup {IDLE},
         DoRefresh(w), RefreshManifest(w),
         wState' = wState, wEpoch' = wEpoch, wNextWalId' = wNextWalId,
         wMachineData' = wMachineData, wReplayId' = wReplayId, IvGUnch
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0b. IvWFactsC(w) BY IvWFacts
<1>1. IvGUnch OBVIOUS
<1>2. CASE NeedsManifestLoad(w)
  <2>0. /\ wManifest' = [wManifest EXCEPT ![w] = ReadLastManifest]
        /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] =
                               [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE]]
    BY <1>2 DEF RefreshManifest
  <2>1. wManifestLoad[w].loaded = FALSE /\ wManifest[w] # ReadLastManifest
    BY <1>2 DEF NeedsManifestLoad
  <2>n. /\ wState'[w] = wState[w] /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = ReadLastManifest
        /\ wManifestLoad'[w] = [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE] /\ wNextWalId'[w] = wNextWalId[w]
        /\ wMachineData'[w] = wMachineData[w] /\ wReplayId'[w] = wReplayId[w]
    BY <2>0, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
  <2>c. /\ IvWInvS(wState[w], wEpoch[w], ReadLastManifest, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], wNextWalId[w], wMachineData[w], wReplayId[w],
                ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                      wState[w], wEpoch[w], ReadLastManifest, [loaded |-> TRUE, checked |-> FALSE, valid |-> FALSE], wNextWalId[w], ReadLastManifest, LastWalId, boundary.manifestId)
    BY <2>1, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
  <2>t. TypeOK'
    BY <2>0, <2>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, TypeOK, IvGUnch, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
  <2>u. \A u \in Writers \ {w} : IvWLoc(u)
    BY <2>0, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
  <2>p. IvWInvP(w) /\ IvLocCondP(w)
    BY <2>n, <2>c, <1>1 DEF IvWInvP, IvLocCondP
  <2> QED BY <2>t, <2>u, <2>p, <1>1, IvLocalStep
<1>3. CASE ~NeedsManifestLoad(w)
  <2>1. wManifestLoad[w].checked = FALSE BY <1>3 DEF DoRefresh
  <2>0. /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] =
                               [loaded  |-> TRUE,
                                checked |-> TRUE,
                                valid   |-> wManifest[w].id > boundary.manifestId]]
        /\ wManifest' = wManifest
    BY <1>3, <2>1 DEF RefreshManifest
  <2>2. wManifestLoad[w].loaded = TRUE \/ wManifest[w] = ReadLastManifest
    BY <1>3, <1>0b DEF NeedsManifestLoad, IvWFactsC, IvLdType
  <2>n. /\ wState'[w] = wState[w] /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = wManifest[w]
        /\ wManifestLoad'[w] = [loaded |-> TRUE, checked |-> TRUE, valid |-> wManifest[w].id > boundary.manifestId] /\ wNextWalId'[w] = wNextWalId[w]
        /\ wMachineData'[w] = wMachineData[w] /\ wReplayId'[w] = wReplayId[w]
    BY <2>0, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
  <2>c. /\ IvWInvS(wState[w], wEpoch[w], wManifest[w], [loaded |-> TRUE, checked |-> TRUE, valid |-> wManifest[w].id > boundary.manifestId], wNextWalId[w], wMachineData[w], wReplayId[w],
                ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                      wState[w], wEpoch[w], wManifest[w], [loaded |-> TRUE, checked |-> TRUE, valid |-> wManifest[w].id > boundary.manifestId], wNextWalId[w], ReadLastManifest, LastWalId, boundary.manifestId)
    BY <2>1, <2>2, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
  <2>t. TypeOK'
    BY <2>0, <2>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, TypeOK, IvGUnch, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
  <2>u. \A u \in Writers \ {w} : IvWLoc(u)
    BY <2>0, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
  <2>p. IvWInvP(w) /\ IvLocCondP(w)
    BY <2>n, <2>c, <1>1 DEF IvWInvP, IvLocCondP
  <2> QED BY <2>t, <2>u, <2>p, <1>1, IvLocalStep
<1> QED BY <1>2, <1>3

LEMMA IvFenceStep ==
  ASSUME IvInv, NEW w \in Writers, wState[w] \in IvValidate,
         ~DoRefresh(w),
         wManifestLoad[w].valid = FALSE \/ wEpoch[w] < wManifest[w].writerEpoch,
         wState' = [wState EXCEPT ![w] = FENCED],
         ManifestRefreshed(w),
         wEpoch' = wEpoch, wNextWalId' = wNextWalId,
         wMachineData' = wMachineData, wReplayId' = wReplayId, IvGUnch
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0b. IvWFactsC(w) BY IvWFacts
<1>1. IvGUnch OBVIOUS
<1>2. /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] = [checked |-> FALSE, loaded |-> FALSE, valid |-> FALSE]]
      /\ wManifest' = wManifest
  BY DEF ManifestRefreshed
<1>3. wManifestLoad[w].checked = TRUE /\ (wManifestLoad[w].loaded = TRUE \/ wManifest[w] = ReadLastManifest)
  BY <1>0b DEF DoRefresh, NeedsManifestLoad, IvWFactsC, IvLdType
<1>4. ~IvOwnS(wState[w], wManifest[w], wEpoch[w], ReadLastManifest)
  BY <1>3, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
<1>n. /\ wState'[w] = FENCED /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = wManifest[w]
      /\ wManifestLoad'[w] = IvResetLoad /\ wNextWalId'[w] = wNextWalId[w]
      /\ wMachineData'[w] = wMachineData[w] /\ wReplayId'[w] = wReplayId[w]
  BY <1>2, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
<1>c. /\ IvWInvS(FENCED, wEpoch[w], wManifest[w], IvResetLoad, wNextWalId[w], wMachineData[w], wReplayId[w],
              ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
      /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                    FENCED, wEpoch[w], wManifest[w], IvResetLoad, wNextWalId[w], ReadLastManifest, LastWalId, boundary.manifestId)
  BY <1>3, <1>4, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
  DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
<1>t. TypeOK'
  BY <1>2, <1>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
  DEF IvBasicC, IvWFactsC, TypeOK, IvGUnch, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
<1>u. \A u \in Writers \ {w} : IvWLoc(u)
  BY <1>2, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
<1>p. IvWInvP(w) /\ IvLocCondP(w)
  BY <1>n, <1>c, <1>1 DEF IvWInvP, IvLocCondP
<1> QED BY <1>t, <1>u, <1>p, <1>1, IvLocalStep

LEMMA IvIllegalImpossible ==
  ASSUME IvInv, NEW w \in Writers, wState[w] \in IvValidate,
         wEpoch[w] > wManifest[w].writerEpoch
  PROVE FALSE
<1>0a. IvBasicC BY IvBasic
<1>0b. IvWFactsC(w) BY IvWFacts
<1> QED BY <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType

LEMMA IvNFPassImpossible ==
  ASSUME IvInv, NEW w \in Writers, wState[w] = VALIDATE_BEFORE_NOT_FOUND,
         ~DoRefresh(w), wManifestLoad[w].valid, wEpoch[w] = wManifest[w].writerEpoch
  PROVE FALSE
<1>0b. IvWFactsC(w) BY IvWFacts
<1>1. IvWillPassS(wManifest[w], wEpoch[w], wManifestLoad[w], ReadLastManifest) BY IvPassWP
<1> QED BY <1>0b, <1>1 DEF IvWFactsC, IvWInvS, IvW_NFS

LEMMA IvActVRetry ==
  ASSUME IvInv, NEW w \in Writers, ValidateEpochBeforeWalFenceRetry(w)
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0b. IvWFactsC(w) BY IvWFacts
<1>1. /\ wState[w] = VALIDATE_BEFORE_RETRY
      /\ IvGUnch
      /\ wEpoch' = wEpoch /\ wMachineData' = wMachineData /\ wReplayId' = wReplayId
  BY DEF ValidateEpochBeforeWalFenceRetry, IvGUnch, storeVars, gcVars, auxVars
<1>a. wManifest[w] # NIL /\ wManifest[w] \in ManifestType /\ wEpoch[w] \in Nat
      /\ wManifestLoad[w] \in IvLdType
  BY <1>1, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvWFactsC, IvWInvS, IvW_NilS
<1>2. CASE DoRefresh(w)
  <2>1. RefreshManifest(w) /\ wState' = wState /\ wNextWalId' = wNextWalId /\ wReplayId' = wReplayId
    BY <1>2 DEF ValidateEpochBeforeWalFenceRetry
  <2> QED BY <2>1, <1>1, <1>2, IvRefreshStep DEF IvValidate
<1>3. CASE ~DoRefresh(w) /\ (wManifestLoad[w].valid = FALSE \/ wEpoch[w] < wManifest[w].writerEpoch)
  <2>1. wState' = [wState EXCEPT ![w] = FENCED] /\ ManifestRefreshed(w)
        /\ wNextWalId' = wNextWalId /\ wReplayId' = wReplayId
    BY <1>3, <1>a DEF ValidateEpochBeforeWalFenceRetry, IvLdType
  <2> QED BY <2>1, <1>1, <1>3, IvFenceStep DEF IvValidate
<1>4. CASE ~DoRefresh(w) /\ wManifestLoad[w].valid /\ wEpoch[w] > wManifest[w].writerEpoch
  BY <1>4, <1>1, IvIllegalImpossible DEF IvValidate
<1>5. CASE ~DoRefresh(w) /\ wManifestLoad[w].valid /\ wEpoch[w] = wManifest[w].writerEpoch
  <2>0. wNextWalId' = [wNextWalId EXCEPT ![w] = @ + 1] /\ wState' = [wState EXCEPT ![w] = WRITE_FENCE] /\ ManifestRefreshed(w) /\ wReplayId' = wReplayId
    BY <1>5, <1>a DEF ValidateEpochBeforeWalFenceRetry, IvLdType
  <2>1. IvWillPassS(wManifest[w], wEpoch[w], wManifestLoad[w], ReadLastManifest)
    BY <1>5, IvPassWP
  <2>2. /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] = [checked |-> FALSE, loaded |-> FALSE, valid |-> FALSE]]
        /\ wManifest' = wManifest
    BY <2>0 DEF ManifestRefreshed
  <2>n. /\ wState'[w] = WRITE_FENCE /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = wManifest[w]
        /\ wManifestLoad'[w] = IvResetLoad /\ wNextWalId'[w] = (wNextWalId[w] + 1)
        /\ wMachineData'[w] = wMachineData[w] /\ wReplayId'[w] = wReplayId[w]
    BY <2>0, <2>2, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
  <2>c. /\ IvWInvS(WRITE_FENCE, wEpoch[w], wManifest[w], IvResetLoad, (wNextWalId[w] + 1), wMachineData[w], wReplayId[w],
                ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                      WRITE_FENCE, wEpoch[w], wManifest[w], IvResetLoad, (wNextWalId[w] + 1), ReadLastManifest, LastWalId, boundary.manifestId)
    BY <1>1, <1>5, <2>1, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
  <2>t. TypeOK'
    BY <1>a, <2>0, <2>2, <1>1, <2>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, TypeOK, IvGUnch, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
  <2>u. \A u \in Writers \ {w} : IvWLoc(u)
    BY <2>0, <2>2, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
  <2>p. IvWInvP(w) /\ IvLocCondP(w)
    BY <2>n, <2>c, <1>1 DEF IvWInvP, IvLocCondP
  <2> QED BY <2>t, <2>u, <2>p, <1>1, IvLocalStep
<1> QED BY <1>2, <1>3, <1>4, <1>5, <1>a, TLP!SMTT("r30") DEF IvLdType, ManifestType

LEMMA IvActVReplay ==
  ASSUME IvInv, NEW w \in Writers, ValidateEpochBeforeReplay(w)
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0b. IvWFactsC(w) BY IvWFacts
<1>1. /\ wState[w] = VALIDATE_BEFORE_REPLAY
      /\ IvGUnch
      /\ wEpoch' = wEpoch /\ wMachineData' = wMachineData
  BY DEF ValidateEpochBeforeReplay, IvGUnch, storeVars, gcVars, auxVars
<1>a. wManifest[w] # NIL /\ wManifest[w] \in ManifestType /\ wEpoch[w] \in Nat
      /\ wManifestLoad[w] \in IvLdType
  BY <1>1, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvWFactsC, IvWInvS, IvW_NilS
<1>2. CASE DoRefresh(w)
  <2>1. RefreshManifest(w) /\ wState' = wState /\ wNextWalId' = wNextWalId /\ wReplayId' = wReplayId
    BY <1>2 DEF ValidateEpochBeforeReplay
  <2> QED BY <2>1, <1>1, <1>2, IvRefreshStep DEF IvValidate
<1>3. CASE ~DoRefresh(w) /\ (wManifestLoad[w].valid = FALSE \/ wEpoch[w] < wManifest[w].writerEpoch)
  <2>1. wState' = [wState EXCEPT ![w] = FENCED] /\ ManifestRefreshed(w)
        /\ wNextWalId' = wNextWalId /\ wReplayId' = wReplayId
    BY <1>3, <1>a DEF ValidateEpochBeforeReplay, IvLdType
  <2> QED BY <2>1, <1>1, <1>3, IvFenceStep DEF IvValidate
<1>4. CASE ~DoRefresh(w) /\ wManifestLoad[w].valid /\ wEpoch[w] > wManifest[w].writerEpoch
  BY <1>4, <1>1, IvIllegalImpossible DEF IvValidate
<1>5. CASE ~DoRefresh(w) /\ wManifestLoad[w].valid /\ wEpoch[w] = wManifest[w].writerEpoch
  <2>0. wNextWalId' = [wNextWalId EXCEPT ![w] = @ + 1] /\ wReplayId' = [wReplayId EXCEPT ![w] = wManifest[w].replayAfterWalId] /\ wState' = [wState EXCEPT ![w] = LOAD_SNAPSHOT] /\ ManifestRefreshed(w)
    BY <1>5, <1>a DEF ValidateEpochBeforeReplay, IvLdType
  <2>1. IvWillPassS(wManifest[w], wEpoch[w], wManifestLoad[w], ReadLastManifest)
    BY <1>5, IvPassWP
  <2>2. /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] = [checked |-> FALSE, loaded |-> FALSE, valid |-> FALSE]]
        /\ wManifest' = wManifest
    BY <2>0 DEF ManifestRefreshed
  <2>n. /\ wState'[w] = LOAD_SNAPSHOT /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = wManifest[w]
        /\ wManifestLoad'[w] = IvResetLoad /\ wNextWalId'[w] = (wNextWalId[w] + 1)
        /\ wMachineData'[w] = wMachineData[w] /\ wReplayId'[w] = wManifest[w].replayAfterWalId
    BY <2>0, <2>2, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
  <2>c. /\ IvWInvS(LOAD_SNAPSHOT, wEpoch[w], wManifest[w], IvResetLoad, (wNextWalId[w] + 1), wMachineData[w], wManifest[w].replayAfterWalId,
                ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                      LOAD_SNAPSHOT, wEpoch[w], wManifest[w], IvResetLoad, (wNextWalId[w] + 1), ReadLastManifest, LastWalId, boundary.manifestId)
    BY <1>1, <1>5, <2>1, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
  <2>t. TypeOK'
    BY <1>a, <2>0, <2>2, <1>1, <2>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, TypeOK, IvGUnch, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
  <2>u. \A u \in Writers \ {w} : IvWLoc(u)
    BY <2>0, <2>2, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
  <2>p. IvWInvP(w) /\ IvLocCondP(w)
    BY <2>n, <2>c, <1>1 DEF IvWInvP, IvLocCondP
  <2> QED BY <2>t, <2>u, <2>p, <1>1, IvLocalStep
<1> QED BY <1>2, <1>3, <1>4, <1>5, <1>a, TLP!SMTT("r30") DEF IvLdType, ManifestType

LEMMA IvActVAfter ==
  ASSUME IvInv, NEW w \in Writers, ValidateEpochAfterReplay(w)
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0b. IvWFactsC(w) BY IvWFacts
<1>1. /\ wState[w] = VALIDATE_AFTER_REPLAY
      /\ IvGUnch
      /\ wEpoch' = wEpoch /\ wMachineData' = wMachineData /\ wNextWalId' = wNextWalId /\ wReplayId' = wReplayId
  BY DEF ValidateEpochAfterReplay, IvGUnch, storeVars, gcVars, auxVars
<1>a. wManifest[w] # NIL /\ wManifest[w] \in ManifestType /\ wEpoch[w] \in Nat
      /\ wManifestLoad[w] \in IvLdType
  BY <1>1, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvWFactsC, IvWInvS, IvW_NilS
<1>2. CASE DoRefresh(w)
  <2>1. RefreshManifest(w) /\ wState' = wState /\ wNextWalId' = wNextWalId /\ wReplayId' = wReplayId
    BY <1>2 DEF ValidateEpochAfterReplay
  <2> QED BY <2>1, <1>1, <1>2, IvRefreshStep DEF IvValidate
<1>3. CASE ~DoRefresh(w) /\ (wManifestLoad[w].valid = FALSE \/ wEpoch[w] < wManifest[w].writerEpoch)
  <2>1. wState' = [wState EXCEPT ![w] = FENCED] /\ ManifestRefreshed(w)
        /\ wNextWalId' = wNextWalId /\ wReplayId' = wReplayId
    BY <1>3, <1>a DEF ValidateEpochAfterReplay, IvLdType
  <2> QED BY <2>1, <1>1, <1>3, IvFenceStep DEF IvValidate
<1>4. CASE ~DoRefresh(w) /\ wManifestLoad[w].valid /\ wEpoch[w] > wManifest[w].writerEpoch
  BY <1>4, <1>1, IvIllegalImpossible DEF IvValidate
<1>5. CASE ~DoRefresh(w) /\ wManifestLoad[w].valid /\ wEpoch[w] = wManifest[w].writerEpoch
  <2>0. wState' = [wState EXCEPT ![w] = READY] /\ ManifestRefreshed(w)
    BY <1>5, <1>a DEF ValidateEpochAfterReplay, IvLdType
  <2>1. IvWillPassS(wManifest[w], wEpoch[w], wManifestLoad[w], ReadLastManifest)
    BY <1>5, IvPassWP
  <2>2. /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] = [checked |-> FALSE, loaded |-> FALSE, valid |-> FALSE]]
        /\ wManifest' = wManifest
    BY <2>0 DEF ManifestRefreshed
  <2>n. /\ wState'[w] = READY /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = wManifest[w]
        /\ wManifestLoad'[w] = IvResetLoad /\ wNextWalId'[w] = wNextWalId[w]
        /\ wMachineData'[w] = wMachineData[w] /\ wReplayId'[w] = wReplayId[w]
    BY <2>0, <2>2, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
  <2>c. /\ IvWInvS(READY, wEpoch[w], wManifest[w], IvResetLoad, wNextWalId[w], wMachineData[w], wReplayId[w],
                ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                      READY, wEpoch[w], wManifest[w], IvResetLoad, wNextWalId[w], ReadLastManifest, LastWalId, boundary.manifestId)
    BY <1>1, <1>5, <2>1, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
  <2>t. TypeOK'
    BY <1>a, <2>0, <2>2, <1>1, <2>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, TypeOK, IvGUnch, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
  <2>u. \A u \in Writers \ {w} : IvWLoc(u)
    BY <2>0, <2>2, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
  <2>p. IvWInvP(w) /\ IvLocCondP(w)
    BY <2>n, <2>c, <1>1 DEF IvWInvP, IvLocCondP
  <2> QED BY <2>t, <2>u, <2>p, <1>1, IvLocalStep
<1> QED BY <1>2, <1>3, <1>4, <1>5, <1>a, TLP!SMTT("r30") DEF IvLdType, ManifestType

LEMMA IvActVNotFound ==
  ASSUME IvInv, NEW w \in Writers, ValidateBeforeNotFound(w)
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0b. IvWFactsC(w) BY IvWFacts
<1>1. /\ wState[w] = VALIDATE_BEFORE_NOT_FOUND
      /\ IvGUnch
      /\ wEpoch' = wEpoch /\ wMachineData' = wMachineData /\ wNextWalId' = wNextWalId /\ wReplayId' = wReplayId
  BY DEF ValidateBeforeNotFound, IvGUnch, storeVars, gcVars, auxVars
<1>a. wManifest[w] # NIL /\ wManifest[w] \in ManifestType /\ wEpoch[w] \in Nat
      /\ wManifestLoad[w] \in IvLdType
  BY <1>1, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvWFactsC, IvWInvS, IvW_NilS
<1>2. CASE DoRefresh(w)
  <2>1. RefreshManifest(w) /\ wState' = wState /\ wNextWalId' = wNextWalId /\ wReplayId' = wReplayId
    BY <1>2 DEF ValidateBeforeNotFound
  <2> QED BY <2>1, <1>1, <1>2, IvRefreshStep DEF IvValidate
<1>3. CASE ~DoRefresh(w) /\ (wManifestLoad[w].valid = FALSE \/ wEpoch[w] < wManifest[w].writerEpoch)
  <2>1. wState' = [wState EXCEPT ![w] = FENCED] /\ ManifestRefreshed(w)
        /\ wNextWalId' = wNextWalId /\ wReplayId' = wReplayId
    BY <1>3, <1>a DEF ValidateBeforeNotFound, IvLdType
  <2> QED BY <2>1, <1>1, <1>3, IvFenceStep DEF IvValidate
<1>4. CASE ~DoRefresh(w) /\ wManifestLoad[w].valid /\ wEpoch[w] > wManifest[w].writerEpoch
  BY <1>4, <1>1, IvIllegalImpossible DEF IvValidate
<1>5. CASE ~DoRefresh(w) /\ wManifestLoad[w].valid /\ wEpoch[w] = wManifest[w].writerEpoch
  BY <1>5, <1>1, IvNFPassImpossible
<1> QED BY <1>2, <1>3, <1>4, <1>5, <1>a, TLP!SMTT("r30") DEF IvLdType, ManifestType

LEMMA IvActStart ==
  ASSUME IvInv, NEW w \in Writers, StartWriter(w)
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0b. IvWFactsC(w) BY IvWFacts
<1>1. /\ wState[w] = IDLE
      /\ IvGUnch
      /\ wEpoch' = wEpoch /\ wNextWalId' = wNextWalId /\ wMachineData' = wMachineData
      /\ wReplayId' = wReplayId
  BY DEF StartWriter, IvGUnch, storeVars, gcVars, auxVars
<1>a. wManifestLoad[w] \in IvLdType BY <1>0b DEF IvWFactsC
<1>2. CASE DoRefresh(w)
  <2>1. RefreshManifest(w) /\ wState' = wState BY <1>2 DEF StartWriter
  <2> QED BY <2>1, <1>1, <1>2, IvRefreshStep
<1>3. CASE ~DoRefresh(w) /\ wManifestLoad[w].valid = FALSE
  <2>0. wState' = [wState EXCEPT ![w] = IDLE] /\ ManifestRefreshed(w) BY <1>3 DEF StartWriter
  <2>2. /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] = [checked |-> FALSE, loaded |-> FALSE, valid |-> FALSE]]
        /\ wManifest' = wManifest
    BY <2>0 DEF ManifestRefreshed
  <2>n. /\ wState'[w] = IDLE /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = wManifest[w]
        /\ wManifestLoad'[w] = IvResetLoad /\ wNextWalId'[w] = wNextWalId[w]
        /\ wMachineData'[w] = wMachineData[w] /\ wReplayId'[w] = wReplayId[w]
    BY <2>0, <2>2, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
  <2>c. /\ IvWInvS(IDLE, wEpoch[w], wManifest[w], IvResetLoad, wNextWalId[w], wMachineData[w], wReplayId[w],
                ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                      IDLE, wEpoch[w], wManifest[w], IvResetLoad, wNextWalId[w], ReadLastManifest, LastWalId, boundary.manifestId)
    BY <1>1, <1>3, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType, DoRefresh, NeedsManifestLoad
  <2>t. TypeOK'
    BY <2>0, <2>2, <1>1, <2>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, TypeOK, IvGUnch, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
  <2>u. \A u \in Writers \ {w} : IvWLoc(u)
    BY <2>0, <2>2, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
  <2>p. IvWInvP(w) /\ IvLocCondP(w)
    BY <2>n, <2>c, <1>1 DEF IvWInvP, IvLocCondP
  <2> QED BY <2>t, <2>u, <2>p, <1>1, IvLocalStep
<1>4. CASE ~DoRefresh(w) /\ wManifestLoad[w].valid # FALSE
  <2>0. wState' = [wState EXCEPT ![w] = FIND_NEXT_WAL_ID] /\ ManifestRefreshed(w)
    BY <1>4, <1>a DEF StartWriter, IvLdType
  <2>2. /\ wManifestLoad' = [wManifestLoad EXCEPT ![w] = [checked |-> FALSE, loaded |-> FALSE, valid |-> FALSE]]
        /\ wManifest' = wManifest
    BY <2>0 DEF ManifestRefreshed
  <2>n. /\ wState'[w] = FIND_NEXT_WAL_ID /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = wManifest[w]
        /\ wManifestLoad'[w] = IvResetLoad /\ wNextWalId'[w] = wNextWalId[w]
        /\ wMachineData'[w] = wMachineData[w] /\ wReplayId'[w] = wReplayId[w]
    BY <2>0, <2>2, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
  <2>c. /\ IvWInvS(FIND_NEXT_WAL_ID, wEpoch[w], wManifest[w], IvResetLoad, wNextWalId[w], wMachineData[w], wReplayId[w],
                ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                      FIND_NEXT_WAL_ID, wEpoch[w], wManifest[w], IvResetLoad, wNextWalId[w], ReadLastManifest, LastWalId, boundary.manifestId)
    BY <1>1, <1>4, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType, DoRefresh, NeedsManifestLoad
  <2>t. TypeOK'
    BY <2>0, <2>2, <1>1, <2>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, TypeOK, IvGUnch, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
  <2>u. \A u \in Writers \ {w} : IvWLoc(u)
    BY <2>0, <2>2, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
  <2>p. IvWInvP(w) /\ IvLocCondP(w)
    BY <2>n, <2>c, <1>1 DEF IvWInvP, IvLocCondP
  <2> QED BY <2>t, <2>u, <2>p, <1>1, IvLocalStep
<1> QED BY <1>2, <1>3, <1>4

LEMMA IvActFindNext ==
  ASSUME IvInv, NEW w \in Writers, FindNextWalId(w)
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0b. IvWFactsC(w) BY IvWFacts
<1>1. /\ wState[w] = FIND_NEXT_WAL_ID
      /\ wState' = [wState EXCEPT ![w] = CLAIM_EPOCH]
      /\ wNextWalId' = [wNextWalId EXCEPT ![w] = LastWalId + 1]
      /\ IvGUnch
      /\ wEpoch' = wEpoch /\ wManifest' = wManifest /\ wManifestLoad' = wManifestLoad
      /\ wMachineData' = wMachineData /\ wReplayId' = wReplayId
  BY DEF FindNextWalId, IvGUnch, storeVars, gcVars, auxVars
<1>n. /\ wState'[w] = CLAIM_EPOCH /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = wManifest[w]
      /\ wManifestLoad'[w] = wManifestLoad[w] /\ wNextWalId'[w] = (LastWalId + 1)
      /\ wMachineData'[w] = wMachineData[w] /\ wReplayId'[w] = wReplayId[w]
  BY <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
<1>c. /\ IvWInvS(CLAIM_EPOCH, wEpoch[w], wManifest[w], wManifestLoad[w], (LastWalId + 1), wMachineData[w], wReplayId[w],
              ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
      /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                    CLAIM_EPOCH, wEpoch[w], wManifest[w], wManifestLoad[w], (LastWalId + 1), ReadLastManifest, LastWalId, boundary.manifestId)
  BY <1>1, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
  DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
<1>t. TypeOK'
  BY <1>1, <1>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
  DEF IvBasicC, IvWFactsC, TypeOK, IvGUnch, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
<1>u. \A u \in Writers \ {w} : IvWLoc(u)
  BY <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
<1>p. IvWInvP(w) /\ IvLocCondP(w)
  BY <1>n, <1>c, <1>1 DEF IvWInvP, IvLocCondP
<1> QED BY <1>t, <1>u, <1>p, <1>1, IvLocalStep

LEMMA IvActCheck ==
  ASSUME IvInv, NEW w \in Writers, CheckBoundary(w)
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0b. IvWFactsC(w) BY IvWFacts
<1>1. /\ wState[w] = CHECK_BOUNDARY
      /\ IvGUnch
      /\ wManifest' = wManifest /\ wManifestLoad' = wManifestLoad /\ wNextWalId' = wNextWalId
      /\ wMachineData' = wMachineData /\ wReplayId' = wReplayId
  BY DEF CheckBoundary, IvGUnch, storeVars, gcVars, auxVars
<1>a. wManifest[w] # NIL /\ wManifest[w] \in ManifestType /\ boundary \in BoundaryType
  BY <1>0a, <1>0b, <1>1, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS
<1>2. CASE wManifest[w].id <= boundary.manifestId
  <2>0. wState' = [wState EXCEPT ![w] = IDLE] /\ wEpoch' = wEpoch
    BY <1>2, <1>a, TLP!SMTT("r30") DEF CheckBoundary, ManifestType, BoundaryType
  <2>n. /\ wState'[w] = IDLE /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = wManifest[w]
        /\ wManifestLoad'[w] = wManifestLoad[w] /\ wNextWalId'[w] = wNextWalId[w]
        /\ wMachineData'[w] = wMachineData[w] /\ wReplayId'[w] = wReplayId[w]
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
  <2>c. /\ IvWInvS(IDLE, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], wMachineData[w], wReplayId[w],
                ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                      IDLE, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], ReadLastManifest, LastWalId, boundary.manifestId)
    BY <1>1, <1>2, <1>a, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType, BoundaryType
  <2>t. TypeOK'
    BY <2>0, <1>1, <2>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, TypeOK, IvGUnch, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
  <2>u. \A u \in Writers \ {w} : IvWLoc(u)
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
  <2>p. IvWInvP(w) /\ IvLocCondP(w)
    BY <2>n, <2>c, <1>1 DEF IvWInvP, IvLocCondP
  <2> QED BY <2>t, <2>u, <2>p, <1>1, IvLocalStep
<1>3. CASE wManifest[w].id > boundary.manifestId
  <2>0. wEpoch' = [wEpoch EXCEPT ![w] = wManifest[w].writerEpoch]
        /\ wState' = [wState EXCEPT ![w] = WRITE_FENCE]
    BY <1>3, <1>a, TLP!SMTT("r30") DEF CheckBoundary, ManifestType, BoundaryType
  <2>n. /\ wState'[w] = WRITE_FENCE /\ wEpoch'[w] = wManifest[w].writerEpoch /\ wManifest'[w] = wManifest[w]
        /\ wManifestLoad'[w] = wManifestLoad[w] /\ wNextWalId'[w] = wNextWalId[w]
        /\ wMachineData'[w] = wMachineData[w] /\ wReplayId'[w] = wReplayId[w]
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
  <2>c. /\ IvWInvS(WRITE_FENCE, wManifest[w].writerEpoch, wManifest[w], wManifestLoad[w], wNextWalId[w], wMachineData[w], wReplayId[w],
                ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                      WRITE_FENCE, wManifest[w].writerEpoch, wManifest[w], wManifestLoad[w], wNextWalId[w], ReadLastManifest, LastWalId, boundary.manifestId)
    BY <1>1, <1>3, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
  <2>t. TypeOK'
    BY <1>a, <2>0, <1>1, <2>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, TypeOK, IvGUnch, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
  <2>u. \A u \in Writers \ {w} : IvWLoc(u)
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
  <2>p. IvWInvP(w) /\ IvLocCondP(w)
    BY <2>n, <2>c, <1>1 DEF IvWInvP, IvLocCondP
  <2> QED BY <2>t, <2>u, <2>p, <1>1, IvLocalStep
<1> QED BY <1>2, <1>3, <1>a, TLP!SMTT("r30") DEF ManifestType, BoundaryType

LEMMA IvActLoadSnap ==
  ASSUME IvInv, NEW w \in Writers, LoadSnapshot(w)
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0b. IvWFactsC(w) BY IvWFacts
<1>1. /\ wState[w] = LOAD_SNAPSHOT
      /\ IvGUnch
      /\ wEpoch' = wEpoch /\ wManifest' = wManifest /\ wManifestLoad' = wManifestLoad
      /\ wNextWalId' = wNextWalId
  BY DEF LoadSnapshot, IvGUnch, storeVars, gcVars, auxVars
<1>a. wManifest[w] # NIL /\ wManifest[w] \in ManifestType
  BY <1>0b, <1>1, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvWFactsC, IvWInvS, IvW_NilS
<1> DEFINE sid == wManifest[w].replayAfterWalId - 1
<1> DEFINE rs == IF sid = 0 THEN <<>> ELSE ReadSnapshot(sid)
<1>b. IvOwnS(wState[w], wManifest[w], wEpoch[w], ReadLastManifest) =>
        /\ rs # NIL
        /\ IvHPh(rs, ReadLastManifest.replayAfterWalId, auxWrittenEntries)
  <2> SUFFICES ASSUME IvOwnS(wState[w], wManifest[w], wEpoch[w], ReadLastManifest)
               PROVE /\ rs # NIL
                     /\ IvHPh(rs, ReadLastManifest.replayAfterWalId, auxWrittenEntries)
    OBVIOUS
  <2>1. wManifest[w] = ReadLastManifest BY <1>0b DEF IvWFactsC, IvWInvS, IvO_ManS
  <2>2. CASE ReadLastManifest.replayAfterWalId = 1
    <3>1. rs = <<>> BY <2>1, <2>2
    <3>2. \A i \in 1..Len(auxWrittenEntries) : auxWrittenEntries[i].walId >= 1
      BY <1>0a DEF IvBasicC, IvWalInv, IvL_HRange
    <3>3. IvHPh(<<>>, 1, auxWrittenEntries) BY <3>2, <1>0a, IvHPEmpty DEF IvBasicC
    <3> QED BY <3>1, <3>3, <2>2, SentinelDomain
  <2>3. CASE ReadLastManifest.replayAfterWalId # 1
    <3>1. /\ ReadLastManifest.replayAfterWalId - 1 \in DOMAIN snapshot
          /\ IvHPh(snapshot[ReadLastManifest.replayAfterWalId - 1],
                   ReadLastManifest.replayAfterWalId, auxWrittenEntries)
      BY <2>3, <1>0a DEF IvBasicC, IvWalInv, IvL_Snap
    <3>2. sid # 0 /\ sid = ReadLastManifest.replayAfterWalId - 1
      BY <2>1, <2>3, <1>0a, TLP!SMTT("r30") DEF IvBasicC, ManifestType
    <3>3. rs = snapshot[sid] BY <3>1, <3>2 DEF ReadSnapshot
    <3>4. snapshot[sid] \in Seq(Values) BY <3>1, <3>2, <1>0a DEF IvBasicC, TypeOK
    <3> QED BY <3>1, <3>2, <3>3, <3>4, SentinelDomain
  <2> QED BY <2>2, <2>3
<1>2. CASE rs = NIL
  <2>0. wState' = [wState EXCEPT ![w] = FENCED] /\ wMachineData' = wMachineData
        /\ wReplayId' = wReplayId
    BY <1>2 DEF LoadSnapshot
  <2>1. ~IvOwnS(wState[w], wManifest[w], wEpoch[w], ReadLastManifest) BY <1>b, <1>2
  <2>n. /\ wState'[w] = FENCED /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = wManifest[w]
        /\ wManifestLoad'[w] = wManifestLoad[w] /\ wNextWalId'[w] = wNextWalId[w]
        /\ wMachineData'[w] = wMachineData[w] /\ wReplayId'[w] = wReplayId[w]
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
  <2>c. /\ IvWInvS(FENCED, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], wMachineData[w], wReplayId[w],
                ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                      FENCED, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], ReadLastManifest, LastWalId, boundary.manifestId)
    BY <1>1, <2>1, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
  <2>t. TypeOK'
    BY <2>0, <1>1, <2>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, TypeOK, IvGUnch, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
  <2>u. \A u \in Writers \ {w} : IvWLoc(u)
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
  <2>p. IvWInvP(w) /\ IvLocCondP(w)
    BY <2>n, <2>c, <1>1 DEF IvWInvP, IvLocCondP
  <2> QED BY <2>t, <2>u, <2>p, <1>1, IvLocalStep
<1>3. CASE rs # NIL
  <2>0. /\ wMachineData' = [wMachineData EXCEPT ![w] = rs]
        /\ wReplayId' = [wReplayId EXCEPT ![w] = wManifest[w].replayAfterWalId]
        /\ wState' = [wState EXCEPT ![w] = REPLAY_WAL]
    BY <1>3 DEF LoadSnapshot
  <2>1. rs \in Seq(Values)
    BY <1>3, <1>0a DEF ReadSnapshot, IvBasicC, TypeOK
  <2>n. /\ wState'[w] = REPLAY_WAL /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = wManifest[w]
        /\ wManifestLoad'[w] = wManifestLoad[w] /\ wNextWalId'[w] = wNextWalId[w]
        /\ wMachineData'[w] = rs /\ wReplayId'[w] = wManifest[w].replayAfterWalId
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
  <2>c. /\ IvWInvS(REPLAY_WAL, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], rs, wManifest[w].replayAfterWalId,
                ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                      REPLAY_WAL, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], ReadLastManifest, LastWalId, boundary.manifestId)
    BY <1>1, <1>a, <1>b, <2>1, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
  <2>t. TypeOK'
    BY <1>a, <2>1, <2>0, <1>1, <2>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, TypeOK, IvGUnch, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
  <2>u. \A u \in Writers \ {w} : IvWLoc(u)
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
  <2>p. IvWInvP(w) /\ IvLocCondP(w)
    BY <2>n, <2>c, <1>1 DEF IvWInvP, IvLocCondP
  <2> QED BY <2>t, <2>u, <2>p, <1>1, IvLocalStep
<1> QED BY <1>2, <1>3

LEMMA IvActReplay ==
  ASSUME IvInv, NEW w \in Writers, ReplayWAL(w)
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0b. IvWFactsC(w) BY IvWFacts
<1>1. /\ wState[w] = REPLAY_WAL
      /\ IvGUnch
      /\ wEpoch' = wEpoch /\ wNextWalId' = wNextWalId /\ wManifest' = wManifest
      /\ wManifestLoad' = wManifestLoad
  BY DEF ReplayWAL, IvGUnch, storeVars, gcVars, auxVars
<1>a. /\ wManifest[w] # NIL /\ wManifest[w] \in ManifestType
      /\ wManifestLoad[w] = IvResetLoad
      /\ wManifest[w].writerEpoch = wEpoch[w]
  BY <1>0b, <1>1, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvWFactsC, IvWInvS, IvW_NilS, IvW_ResetS, IvW_EpEqS, IvActive, IvValidate, IvLdType, ManifestType
<1> DEFINE id == wReplayId[w]
<1> DEFINE rd == ReadWalEntry(id)
<1>b. IvOwnS(wState[w], wManifest[w], wEpoch[w], ReadLastManifest) =>
        /\ ReadLastManifest.replayAfterWalId <= id
        /\ id <= wNextWalId[w]
        /\ wNextWalId[w] = LastWalId + 1
        /\ IvHPh(wMachineData[w], id, auxWrittenEntries)
        /\ (id # wNextWalId[w] => id \in DOMAIN wal)
  <2> SUFFICES ASSUME IvOwnS(wState[w], wManifest[w], wEpoch[w], ReadLastManifest)
               PROVE /\ ReadLastManifest.replayAfterWalId <= id
                     /\ id <= wNextWalId[w]
                     /\ wNextWalId[w] = LastWalId + 1
                     /\ IvHPh(wMachineData[w], id, auxWrittenEntries)
                     /\ (id # wNextWalId[w] => id \in DOMAIN wal)
    OBVIOUS
  <2>1. /\ ReadLastManifest.replayAfterWalId <= id
        /\ id <= wNextWalId[w]
        /\ wNextWalId[w] = LastWalId + 1
        /\ IvHPh(wMachineData[w], id, auxWrittenEntries)
    BY <1>0b, <1>1, IvDist1, IvDist2, IvDist3, IvDist4 DEF IvWFactsC, IvWInvS, IvO_ReplayS, IvO_FrontS, IvNextS, IvPost
  <2>2. \A i \in ReadLastManifest.replayAfterWalId..LastWalId : i \in DOMAIN wal
    BY <1>0a DEF IvBasicC, IvWalInv, IvL_NH
  <2> QED BY <2>1, <2>2, <1>0a, <1>0b, TLP!SMTT("r30") DEF IvBasicC, IvWFactsC
<1>c. id \in DOMAIN wal => rd = wal[id] /\ wal[id] \in WALObjectType
  BY <1>0a DEF ReadWalEntry, IvBasicC, TypeOK
<1>d. id \notin DOMAIN wal => rd = NIL
  BY DEF ReadWalEntry
<1>2. CASE id = wNextWalId[w]
  <2>0. wState' = [wState EXCEPT ![w] = VALIDATE_AFTER_REPLAY]
        /\ wReplayId' = [wReplayId EXCEPT ![w] = 0]
        /\ wMachineData' = wMachineData
    BY <1>2 DEF ReplayWAL
  <2>n. /\ wState'[w] = VALIDATE_AFTER_REPLAY /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = wManifest[w]
        /\ wManifestLoad'[w] = wManifestLoad[w] /\ wNextWalId'[w] = wNextWalId[w]
        /\ wMachineData'[w] = wMachineData[w] /\ wReplayId'[w] = 0
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
  <2>c. /\ IvWInvS(VALIDATE_AFTER_REPLAY, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], wMachineData[w], 0,
                ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                      VALIDATE_AFTER_REPLAY, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], ReadLastManifest, LastWalId, boundary.manifestId)
    BY <1>1, <1>a, <1>b, <1>2, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
  <2>t. TypeOK'
    BY <2>0, <1>1, <2>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, TypeOK, IvGUnch, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
  <2>u. \A u \in Writers \ {w} : IvWLoc(u)
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
  <2>p. IvWInvP(w) /\ IvLocCondP(w)
    BY <2>n, <2>c, <1>1 DEF IvWInvP, IvLocCondP
  <2> QED BY <2>t, <2>u, <2>p, <1>1, IvLocalStep
<1>3. CASE id # wNextWalId[w] /\ rd = NIL
  <2>0. wState' = [wState EXCEPT ![w] = VALIDATE_BEFORE_NOT_FOUND]
        /\ wReplayId' = wReplayId /\ wMachineData' = wMachineData
    BY <1>3 DEF ReplayWAL
  <2>1. ~IvOwnS(wState[w], wManifest[w], wEpoch[w], ReadLastManifest)
    BY <1>3, <1>b, <1>c, SentinelDomain
  <2>n. /\ wState'[w] = VALIDATE_BEFORE_NOT_FOUND /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = wManifest[w]
        /\ wManifestLoad'[w] = wManifestLoad[w] /\ wNextWalId'[w] = wNextWalId[w]
        /\ wMachineData'[w] = wMachineData[w] /\ wReplayId'[w] = wReplayId[w]
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
  <2>c. /\ IvWInvS(VALIDATE_BEFORE_NOT_FOUND, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], wMachineData[w], wReplayId[w],
                ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                      VALIDATE_BEFORE_NOT_FOUND, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], ReadLastManifest, LastWalId, boundary.manifestId)
    BY <1>1, <1>a, <2>1, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
  <2>t. TypeOK'
    BY <2>0, <1>1, <2>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, TypeOK, IvGUnch, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
  <2>u. \A u \in Writers \ {w} : IvWLoc(u)
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
  <2>p. IvWInvP(w) /\ IvLocCondP(w)
    BY <2>n, <2>c, <1>1 DEF IvWInvP, IvLocCondP
  <2> QED BY <2>t, <2>u, <2>p, <1>1, IvLocalStep
<1>4. CASE id # wNextWalId[w] /\ rd # NIL /\ rd.kind = DATA
  <2>0. wMachineData' = [wMachineData EXCEPT ![w] = Append(@, rd.value)]
        /\ wReplayId' = [wReplayId EXCEPT ![w] = @ + 1]
        /\ wState' = wState
    BY <1>4 DEF ReplayWAL
  <2>1. id \in DOMAIN wal /\ rd = wal[id] /\ rd.value \in Values
    <3>1. id \in DOMAIN wal BY <1>4, <1>d
    <3>2. wal[id] \in DataObjectType BY <3>1, <1>c, <1>4, IvDist1, IvDist2, IvDist3, IvDist4 DEF WALObjectType, DataObjectType, FenceObjectType
    <3> QED BY <3>1, <3>2, <1>c DEF DataObjectType
  <2>2. IvOwnS(wState[w], wManifest[w], wEpoch[w], ReadLastManifest) =>
          IvHPh(Append(wMachineData[w], rd.value), id + 1, auxWrittenEntries)
    <3> SUFFICES ASSUME IvOwnS(wState[w], wManifest[w], wEpoch[w], ReadLastManifest)
                 PROVE IvHPh(Append(wMachineData[w], rd.value), id + 1, auxWrittenEntries)
      OBVIOUS
    <3>1. wal[id].kind = DATA BY <2>1, <1>4
    <3>2. PICK i0 \in 1..Len(auxWrittenEntries) :
             auxWrittenEntries[i0].walId = id /\ auxWrittenEntries[i0].value = wal[id].value
      BY <3>1, <2>1, <1>0a DEF IvBasicC, IvWalInv, IvL_DH
    <3>3. \A i, k \in 1..Len(auxWrittenEntries) :
             i < k => auxWrittenEntries[i].walId < auxWrittenEntries[k].walId
      BY <1>0a DEF IvBasicC, IvWalInv, IvL_HInc
    <3>4. IvHPh(wMachineData[w], id, auxWrittenEntries) BY <1>b
    <3>5. IvHPh(Append(wMachineData[w], auxWrittenEntries[i0].value), id + 1, auxWrittenEntries)
      BY <3>2, <3>3, <3>4, <1>0a, <1>0b, IvHPData DEF IvBasicC, IvWFactsC
    <3> QED BY <3>5, <3>2, <2>1
  <2>n. /\ wState'[w] = REPLAY_WAL /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = wManifest[w]
        /\ wManifestLoad'[w] = wManifestLoad[w] /\ wNextWalId'[w] = wNextWalId[w]
        /\ wMachineData'[w] = (Append(wMachineData[w], rd.value)) /\ wReplayId'[w] = (wReplayId[w] + 1)
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
  <2>c. /\ IvWInvS(REPLAY_WAL, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], (Append(wMachineData[w], rd.value)), (wReplayId[w] + 1),
                ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                      REPLAY_WAL, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], ReadLastManifest, LastWalId, boundary.manifestId)
    BY <1>1, <1>a, <1>b, <1>4, <2>2, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
  <2>t. TypeOK'
    BY <2>1, <2>0, <1>1, <2>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, TypeOK, IvGUnch, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
  <2>u. \A u \in Writers \ {w} : IvWLoc(u)
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
  <2>p. IvWInvP(w) /\ IvLocCondP(w)
    BY <2>n, <2>c, <1>1 DEF IvWInvP, IvLocCondP
  <2> QED BY <2>t, <2>u, <2>p, <1>1, IvLocalStep
<1>5. CASE id # wNextWalId[w] /\ rd # NIL /\ rd.kind = FENCE
  <2>0. wReplayId' = [wReplayId EXCEPT ![w] = @ + 1]
        /\ wState' = wState /\ wMachineData' = wMachineData
    BY <1>5, IvDist1, IvDist2, IvDist3, IvDist4 DEF ReplayWAL
  <2>1. id \in DOMAIN wal /\ rd = wal[id] BY <1>5, <1>c, <1>d
  <2>2. IvOwnS(wState[w], wManifest[w], wEpoch[w], ReadLastManifest) =>
          IvHPh(wMachineData[w], id + 1, auxWrittenEntries)
    <3> SUFFICES ASSUME IvOwnS(wState[w], wManifest[w], wEpoch[w], ReadLastManifest)
                 PROVE IvHPh(wMachineData[w], id + 1, auxWrittenEntries)
      OBVIOUS
    <3>1. \A i \in 1..Len(auxWrittenEntries) : auxWrittenEntries[i].walId # id
      <4> SUFFICES ASSUME NEW i \in 1..Len(auxWrittenEntries), auxWrittenEntries[i].walId = id
                   PROVE FALSE
        OBVIOUS
      <4>1. auxWrittenEntries[i].walId >= ReadLastManifest.replayAfterWalId BY <1>b
      <4>2. wal[id].kind = DATA BY <4>1, <1>0a DEF IvBasicC, IvWalInv, IvL_WH
      <4> QED BY <4>2, <2>1, <1>5, IvDist1, IvDist2, IvDist3, IvDist4
    <3>2. IvHPh(wMachineData[w], id, auxWrittenEntries) BY <1>b
    <3> QED BY <3>1, <3>2, <1>0a, <1>0b, IvHPSkip DEF IvBasicC, IvWFactsC
  <2>n. /\ wState'[w] = REPLAY_WAL /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = wManifest[w]
        /\ wManifestLoad'[w] = wManifestLoad[w] /\ wNextWalId'[w] = wNextWalId[w]
        /\ wMachineData'[w] = wMachineData[w] /\ wReplayId'[w] = (wReplayId[w] + 1)
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
  <2>c. /\ IvWInvS(REPLAY_WAL, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], wMachineData[w], (wReplayId[w] + 1),
                ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                      REPLAY_WAL, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], ReadLastManifest, LastWalId, boundary.manifestId)
    BY <1>1, <1>a, <1>b, <1>5, <2>2, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
  <2>t. TypeOK'
    BY <2>0, <1>1, <2>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, TypeOK, IvGUnch, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
  <2>u. \A u \in Writers \ {w} : IvWLoc(u)
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
  <2>p. IvWInvP(w) /\ IvLocCondP(w)
    BY <2>n, <2>c, <1>1 DEF IvWInvP, IvLocCondP
  <2> QED BY <2>t, <2>u, <2>p, <1>1, IvLocalStep
<1> QED BY <1>2, <1>3, <1>4, <1>5, <1>c, <1>d DEF WALObjectType, DataObjectType, FenceObjectType

\* ---------------- monotonicity of the per-writer / per-GC invariants ----------------

LEMMA IvWMonoBnd ==
  ASSUME NEW st \in IvWStates, NEW ep, NEW man \in ManifestType \cup {NIL}, NEW ld, NEW nx,
         NEW md, NEW rid, NEW lm, NEW lw, NEW bmid \in Int, NEW bmid2 \in Int,
         NEW wl, NEW sn, NEW hist,
         bmid <= bmid2,
         IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl, sn, hist)
  PROVE /\ IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw, bmid2, wl, sn, hist)
        /\ IvLivePreS(st, man, ep, ld, lm, bmid2) => IvLivePreS(st, man, ep, ld, lm, bmid)
  BY IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvWInvS, IvW_CBS, IvW_NilS, IvLivePreS, ManifestType, IvWStates

LEMMA IvWMonoWalDel ==
  ASSUME NEW st, NEW ep, NEW man, NEW ld, NEW nx, NEW md, NEW rid, NEW lm, NEW lw, NEW bmid,
         NEW wl, NEW wl2, NEW sn, NEW hist,
         \A i \in DOMAIN wl : wl[i].kind = FENCE => (i \in DOMAIN wl2 /\ wl2[i] = wl[i]),
         IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl, sn, hist)
  PROVE IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl2, sn, hist)
  BY TLP!SMTT("r30") DEF IvWInvS, IvW_FrontS

LEMMA IvWMonoSnap ==
  ASSUME NEW st, NEW ep, NEW man, NEW ld, NEW nx \in Int, NEW md, NEW rid,
         NEW lm \in ManifestType, NEW lw \in Int, NEW bmid,
         NEW wl, NEW sn, NEW sn2, NEW hist,
         lm.replayAfterWalId <= lw + 1,
         \A k \in DOMAIN sn : k >= lm.replayAfterWalId - 1 => (k \in DOMAIN sn2 /\ sn2[k] = sn[k]),
         IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl, sn, hist)
  PROVE IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl, sn2, hist)
  BY IvDist1, IvDist2, IvDist3, IvDist4, TLP!SMTT("r30") DEF IvWInvS, IvO_CommitS, IvO_FrontS, IvNextS, IvPost, ManifestType

LEMMA IvGMono ==
  ASSUME NEW gst, NEW gty, NEW glw \in Int, NEW gbd \in BoundaryType \cup {NIL},
         NEW gman \in ManifestType \cup {NIL},
         NEW lm \in ManifestType, NEW lm2 \in ManifestType, NEW lw \in Int, NEW lw2 \in Int,
         NEW bnd \in BoundaryType, NEW bnd2 \in BoundaryType,
         lm.id <= lm2.id, lm.replayAfterWalId <= lm2.replayAfterWalId, lw <= lw2,
         bnd.version <= bnd2.version, bnd.manifestId <= bnd2.manifestId,
         IvGcInvS(gst, gty, glw, gbd, gman, lm, bnd, lw)
  PROVE IvGcInvS(gst, gty, glw, gbd, gman, lm2, bnd2, lw2)
  BY IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS, IvG_DelS, IvG_LwS, ManifestType, BoundaryType, IvGStates

LEMMA IvMStep ==
  ASSUME IvInv, TypeOK', IvManInv', ReadLastManifest' = ReadLastManifest,
         boundary' = boundary, wal' = wal, snapshot' = snapshot, IvWUnch, IvGcVUnch, IvAuxUnch
  PROVE IvInv'
<1>0. /\ wState' = wState /\ wEpoch' = wEpoch /\ wManifest' = wManifest
      /\ wManifestLoad' = wManifestLoad /\ wNextWalId' = wNextWalId
      /\ wMachineData' = wMachineData /\ wReplayId' = wReplayId
      /\ gcType' = gcType /\ gcState' = gcState /\ gcLastWalId' = gcLastWalId
      /\ gcBoundary' = gcBoundary /\ gcManifest' = gcManifest
      /\ auxUsedValues' = auxUsedValues /\ auxWrittenEntries' = auxWrittenEntries
  BY DEF IvWUnch, IvGcVUnch, IvAuxUnch
<1>2. LastWalId' = LastWalId BY IvLWUnch
<1>4. IvWalInv'
  BY <1>0, <1>2
  DEF IvInv, IvWalInv, IvL_Max, IvL_Rep, IvL_NH, IvL_HRange, IvL_HInc, IvL_DH, IvL_WH, IvL_Snap
<1>5. \A gc \in GarbageCollectors : IvGcInv(gc)'
  BY <1>0, <1>2 DEF IvInv, IvGcInv
<1>6. \A u \in Writers : IvWInv(u)'
  BY <1>0, <1>2 DEF IvInv, IvWInv
<1>7. \A u \in Writers : /\ IvOwn(u)' = IvOwn(u)
                         /\ IvLivePre(u)' = IvLivePre(u)
                         /\ IvLivePost(u)' = IvLivePost(u)
                         /\ IvNext(u)' = IvNext(u)
  BY <1>0 DEF IvOwn, IvLivePre, IvLivePost, IvNext
<1>8. IvPairInv'
  BY <1>0, <1>2, <1>7 DEF IvInv, IvPairInv, IvP_Uniq, IvP_Pre, IvP_Post, IvP_Ex
<1> QED BY <1>4, <1>5, <1>6, <1>8 DEF IvInv

LEMMA IvBndStep ==
  ASSUME IvInv, TypeOK', manifest' = manifest, wal' = wal, snapshot' = snapshot, IvWUnch, IvAuxUnch,
         boundary' \in BoundaryType,
         boundary'.manifestId >= boundary.manifestId,
         boundary'.manifestId < ReadLastManifest.id,
         \A g \in GarbageCollectors : IvGcInv(g)'
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0. /\ wState' = wState /\ wEpoch' = wEpoch /\ wManifest' = wManifest
      /\ wManifestLoad' = wManifestLoad /\ wNextWalId' = wNextWalId
      /\ wMachineData' = wMachineData /\ wReplayId' = wReplayId
      /\ auxUsedValues' = auxUsedValues /\ auxWrittenEntries' = auxWrittenEntries
  BY DEF IvWUnch, IvAuxUnch
<1>1. ReadLastManifest' = ReadLastManifest /\ LastManifestId' = LastManifestId BY IvRLMUnch
<1>2. LastWalId' = LastWalId BY IvLWUnch
<1>3. IvManInv'
  BY <1>0a, <1>1, TLP!SMTT("r30") DEF IvBasicC, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep, BoundaryType
<1>4. IvWalInv'
  BY <1>0a, <1>0, <1>1, <1>2
  DEF IvBasicC, IvWalInv, IvL_Max, IvL_Rep, IvL_NH, IvL_HRange, IvL_HInc, IvL_DH, IvL_WH, IvL_Snap
<1>5. \A u \in Writers :
        /\ IvWInv(u)'
        /\ IvLivePre(u)' => IvLivePre(u)
        /\ IvOwn(u)' = IvOwn(u)
        /\ IvLivePost(u)' = IvLivePost(u)
        /\ IvNext(u)' = IvNext(u)
  <2> SUFFICES ASSUME NEW u \in Writers
               PROVE /\ IvWInv(u)'
                     /\ IvLivePre(u)' => IvLivePre(u)
                     /\ IvOwn(u)' = IvOwn(u)
                     /\ IvLivePost(u)' = IvLivePost(u)
                     /\ IvNext(u)' = IvNext(u)
    OBVIOUS
  <2>1. IvWFactsC(u) BY IvWFacts
  <2>2. boundary.manifestId \in Int /\ boundary'.manifestId \in Int
    BY <1>0a DEF IvBasicC, BoundaryType
  <2>3. /\ IvWInvS(wState[u], wEpoch[u], wManifest[u], wManifestLoad[u], wNextWalId[u],
                   wMachineData[u], wReplayId[u], ReadLastManifest, LastWalId,
                   boundary'.manifestId, wal, snapshot, auxWrittenEntries)
        /\ IvLivePreS(wState[u], wManifest[u], wEpoch[u], wManifestLoad[u], ReadLastManifest, boundary'.manifestId)
             => IvLivePreS(wState[u], wManifest[u], wEpoch[u], wManifestLoad[u], ReadLastManifest, boundary.manifestId)
    BY <2>1, <2>2, IvWMonoBnd DEF IvWFactsC
  <2> QED BY <2>3, <1>0, <1>1, <1>2 DEF IvWInv, IvLivePre, IvOwn, IvLivePost, IvNext
<1>6. IvPairInv'
  <2>1. IvP_Uniq' BY <1>5, <1>0a DEF IvBasicC, IvPairInv, IvP_Uniq
  <2>2. IvP_Pre' BY <1>5, <1>0a, <1>0, <1>2 DEF IvBasicC, IvPairInv, IvP_Pre
  <2>3. IvP_Post' BY <1>5, <1>0a, <1>2 DEF IvBasicC, IvPairInv, IvP_Post
  <2>4. IvP_Ex' BY <1>5, <1>0a, <1>1 DEF IvBasicC, IvPairInv, IvP_Ex
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF IvPairInv
<1> QED BY <1>3, <1>4, <1>5, <1>6 DEF IvInv

\* ---------------- GC actions ----------------

LEMMA IvMMI2 ==
  ASSUME NEW gc, DOMAIN manifest \subseteq Nat, gcManifest[gc].id \in Nat, gcManifest[gc].id >= 1
  PROVE MaxManifestId(gc) \in Nat /\ MaxManifestId(gc) < gcManifest[gc].id
  BY IvMMI

LEMMA IvActStartGC ==
  ASSUME IvInv, NEW gc \in GarbageCollectors, StartGC(gc)
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0g. IvGFactsC(gc) BY IvGFacts
<1>1. /\ gcState[gc] = IDLE
      /\ IvGcUnch
      /\ gcBoundary' = gcBoundary /\ gcLastWalId' = gcLastWalId
  BY DEF StartGC, IvGcUnch, storeVars, writerVars, auxVars
<1>2. PICK type \in {MANIFEST_GC, WAL_GC} :
        /\ gcType' = [gcType EXCEPT ![gc] = type]
        /\ gcManifest' = [gcManifest EXCEPT ![gc] = ReadLastManifest]
        /\ gcState' = [gcState EXCEPT ![gc] = LOAD_BOUNDARY]
  BY DEF StartGC
<1>n. /\ gcState'[gc] = LOAD_BOUNDARY /\ gcType'[gc] = type /\ gcLastWalId'[gc] = gcLastWalId[gc]
      /\ gcBoundary'[gc] = gcBoundary[gc] /\ gcManifest'[gc] = ReadLastManifest
  BY <1>2, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK
<1>c. IvGcInvS(LOAD_BOUNDARY, type, gcLastWalId[gc], gcBoundary[gc], ReadLastManifest, ReadLastManifest, boundary, LastWalId)
  BY <1>1, <1>0a, <1>0g, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
  DEF IvBasicC, IvGFactsC, IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS, IvG_DelS, IvG_LwS, ManifestType, BoundaryType, IvGStates
<1>t. TypeOK'
  BY <1>2, <1>1, <1>1, <1>n, <1>0a, <1>0g, SentinelDomain, TLP!SMTT("r30")
  DEF IvBasicC, IvGFactsC, TypeOK, IvGcUnch, IvGStates, BoundaryType, ManifestType
<1>u. \A g \in GarbageCollectors \ {gc} : IvGLoc(g)
  BY <1>2, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvGLoc
<1>p. IvGcInvS(gcState'[gc], gcType'[gc], gcLastWalId'[gc], gcBoundary'[gc], gcManifest'[gc],
              ReadLastManifest, boundary, LastWalId)
  BY <1>n, <1>c
<1> QED BY <1>t, <1>u, <1>p, <1>1, IvGcLocalStep

LEMMA IvActLoadGc ==
  ASSUME IvInv, NEW gc \in GarbageCollectors, LoadGcBoundary(gc)
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0g. IvGFactsC(gc) BY IvGFacts
<1>1. /\ gcState[gc] = LOAD_BOUNDARY
      /\ IvGcUnch
      /\ gcLastWalId' = gcLastWalId /\ gcManifest' = gcManifest /\ gcType' = gcType
  BY DEF LoadGcBoundary, IvGcUnch, storeVars, writerVars, auxVars
<1>a. gcManifest[gc] # NIL /\ gcManifest[gc] \in ManifestType /\ boundary \in BoundaryType
  BY <1>0a, <1>0g, <1>1, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvBasicC, IvGFactsC, IvGcInvS, IvG_ManS
<1>2. CASE gcManifest[gc].id <= boundary.manifestId
  <2>0. gcState' = [gcState EXCEPT ![gc] = IDLE] /\ gcBoundary' = gcBoundary
    BY <1>2, <1>a, TLP!SMTT("r30") DEF LoadGcBoundary, ManifestType, BoundaryType
  <2>n. /\ gcState'[gc] = IDLE /\ gcType'[gc] = gcType[gc] /\ gcLastWalId'[gc] = gcLastWalId[gc]
        /\ gcBoundary'[gc] = gcBoundary[gc] /\ gcManifest'[gc] = gcManifest[gc]
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK
  <2>c. IvGcInvS(IDLE, gcType[gc], gcLastWalId[gc], gcBoundary[gc], gcManifest[gc], ReadLastManifest, boundary, LastWalId)
    BY <1>1, <1>a, <1>0a, <1>0g, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvGFactsC, IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS, IvG_DelS, IvG_LwS, ManifestType, BoundaryType, IvGStates
  <2>t. TypeOK'
    BY <2>0, <1>1, <1>1, <2>n, <1>0a, <1>0g, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvGFactsC, TypeOK, IvGcUnch, IvGStates, BoundaryType, ManifestType
  <2>u. \A g \in GarbageCollectors \ {gc} : IvGLoc(g)
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvGLoc
  <2>p. IvGcInvS(gcState'[gc], gcType'[gc], gcLastWalId'[gc], gcBoundary'[gc], gcManifest'[gc],
                ReadLastManifest, boundary, LastWalId)
    BY <2>n, <2>c
  <2> QED BY <2>t, <2>u, <2>p, <1>1, IvGcLocalStep
<1>3. CASE gcManifest[gc].id > boundary.manifestId
  <2>0. gcBoundary' = [gcBoundary EXCEPT ![gc] = boundary]
        /\ gcState' = [gcState EXCEPT ![gc] = IF gcType[gc] = MANIFEST_GC
                                                THEN COMPUTE_BOUNDARY
                                                ELSE FIND_LAST_WAL_ID]
    BY <1>3, <1>a, TLP!SMTT("r30") DEF LoadGcBoundary, ManifestType, BoundaryType
  <2>n. /\ gcState'[gc] = (IF gcType[gc] = MANIFEST_GC THEN COMPUTE_BOUNDARY ELSE FIND_LAST_WAL_ID) /\ gcType'[gc] = gcType[gc] /\ gcLastWalId'[gc] = gcLastWalId[gc]
        /\ gcBoundary'[gc] = boundary /\ gcManifest'[gc] = gcManifest[gc]
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK
  <2>c. IvGcInvS((IF gcType[gc] = MANIFEST_GC THEN COMPUTE_BOUNDARY ELSE FIND_LAST_WAL_ID), gcType[gc], gcLastWalId[gc], boundary, gcManifest[gc], ReadLastManifest, boundary, LastWalId)
    BY <1>1, <1>a, <1>0a, <1>0g, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvGFactsC, IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS, IvG_DelS, IvG_LwS, ManifestType, BoundaryType, IvGStates
  <2>t. TypeOK'
    BY <1>a, <2>0, <1>1, <1>1, <2>n, <1>0a, <1>0g, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvGFactsC, TypeOK, IvGcUnch, IvGStates, BoundaryType, ManifestType
  <2>u. \A g \in GarbageCollectors \ {gc} : IvGLoc(g)
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvGLoc
  <2>p. IvGcInvS(gcState'[gc], gcType'[gc], gcLastWalId'[gc], gcBoundary'[gc], gcManifest'[gc],
                ReadLastManifest, boundary, LastWalId)
    BY <2>n, <2>c
  <2> QED BY <2>t, <2>u, <2>p, <1>1, IvGcLocalStep
<1> QED BY <1>2, <1>3, <1>a, TLP!SMTT("r30") DEF ManifestType, BoundaryType

LEMMA IvActComputeGc ==
  ASSUME IvInv, NEW gc \in GarbageCollectors, ComputeMaxManifestId(gc)
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0g. IvGFactsC(gc) BY IvGFacts
<1>1. /\ gcState[gc] = COMPUTE_BOUNDARY
      /\ gcBoundary' = [gcBoundary EXCEPT ![gc].manifestId = MaxManifestId(gc)]
      /\ gcState' = [gcState EXCEPT ![gc] = ADVANCE_BOUNDARY]
      /\ IvGcUnch
      /\ gcManifest' = gcManifest /\ gcLastWalId' = gcLastWalId /\ gcType' = gcType
  BY DEF ComputeMaxManifestId, IvGcUnch, storeVars, writerVars, auxVars
<1>a. /\ gcManifest[gc] # NIL /\ gcManifest[gc] \in ManifestType /\ gcManifest[gc].id >= 1
      /\ gcBoundary[gc] # NIL /\ gcBoundary[gc] \in BoundaryType
  BY <1>0a, <1>0g, <1>1, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
  DEF IvBasicC, IvGFactsC, IvGcInvS, IvG_ManS, IvG_BndS
<1>b. MaxManifestId(gc) \in Nat /\ MaxManifestId(gc) < gcManifest[gc].id
  BY <1>a, <1>0a, IvMMI2 DEF IvBasicC, ManifestType
<1>c0. gcBoundary'[gc] = [gcBoundary[gc] EXCEPT !.manifestId = MaxManifestId(gc)]
  BY <1>1, <1>0a DEF IvBasicC, TypeOK
<1>d. [gcBoundary[gc] EXCEPT !.manifestId = MaxManifestId(gc)] \in BoundaryType
      /\ [gcBoundary[gc] EXCEPT !.manifestId = MaxManifestId(gc)].version = gcBoundary[gc].version
      /\ [gcBoundary[gc] EXCEPT !.manifestId = MaxManifestId(gc)].manifestId = MaxManifestId(gc)
  BY <1>a, <1>b DEF BoundaryType
<1>n. /\ gcState'[gc] = ADVANCE_BOUNDARY /\ gcType'[gc] = gcType[gc] /\ gcLastWalId'[gc] = gcLastWalId[gc]
      /\ gcBoundary'[gc] = [gcBoundary[gc] EXCEPT !.manifestId = MaxManifestId(gc)] /\ gcManifest'[gc] = gcManifest[gc]
  BY <1>1, <1>c0, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK
<1>c. IvGcInvS(ADVANCE_BOUNDARY, gcType[gc], gcLastWalId[gc], [gcBoundary[gc] EXCEPT !.manifestId = MaxManifestId(gc)], gcManifest[gc], ReadLastManifest, boundary, LastWalId)
  BY <1>1, <1>a, <1>b, <1>d, <1>0a, <1>0g, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
  DEF IvBasicC, IvGFactsC, IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS, IvG_DelS, IvG_LwS, ManifestType, BoundaryType, IvGStates
<1>t. TypeOK'
  BY <1>a, <1>b, <1>d, <1>1, <1>c0, <1>1, <1>n, <1>0a, <1>0g, SentinelDomain, TLP!SMTT("r30")
  DEF IvBasicC, IvGFactsC, TypeOK, IvGcUnch, IvGStates, BoundaryType, ManifestType
<1>u. \A g \in GarbageCollectors \ {gc} : IvGLoc(g)
  BY <1>1, <1>c0, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvGLoc
<1>p. IvGcInvS(gcState'[gc], gcType'[gc], gcLastWalId'[gc], gcBoundary'[gc], gcManifest'[gc],
              ReadLastManifest, boundary, LastWalId)
  BY <1>n, <1>c
<1> QED BY <1>t, <1>u, <1>p, <1>1, IvGcLocalStep

LEMMA IvActFindLastGc ==
  ASSUME IvInv, NEW gc \in GarbageCollectors, FindLastWalId(gc)
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0g. IvGFactsC(gc) BY IvGFacts
<1>1. /\ gcState[gc] = FIND_LAST_WAL_ID
      /\ gcLastWalId' = [gcLastWalId EXCEPT ![gc] = LastWalId]
      /\ gcState' = [gcState EXCEPT ![gc] = DELETE]
      /\ IvGcUnch
      /\ gcManifest' = gcManifest /\ gcBoundary' = gcBoundary /\ gcType' = gcType
  BY DEF FindLastWalId, IvGcUnch, storeVars, writerVars, auxVars
<1>n. /\ gcState'[gc] = DELETE /\ gcType'[gc] = gcType[gc] /\ gcLastWalId'[gc] = LastWalId
      /\ gcBoundary'[gc] = gcBoundary[gc] /\ gcManifest'[gc] = gcManifest[gc]
  BY <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK
<1>c. IvGcInvS(DELETE, gcType[gc], LastWalId, gcBoundary[gc], gcManifest[gc], ReadLastManifest, boundary, LastWalId)
  BY <1>1, <1>0a, <1>0g, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
  DEF IvBasicC, IvGFactsC, IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS, IvG_DelS, IvG_LwS, ManifestType, BoundaryType, IvGStates
<1>t. TypeOK'
  BY <1>1, <1>1, <1>n, <1>0a, <1>0g, SentinelDomain, TLP!SMTT("r30")
  DEF IvBasicC, IvGFactsC, TypeOK, IvGcUnch, IvGStates, BoundaryType, ManifestType
<1>u. \A g \in GarbageCollectors \ {gc} : IvGLoc(g)
  BY <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvGLoc
<1>p. IvGcInvS(gcState'[gc], gcType'[gc], gcLastWalId'[gc], gcBoundary'[gc], gcManifest'[gc],
              ReadLastManifest, boundary, LastWalId)
  BY <1>n, <1>c
<1> QED BY <1>t, <1>u, <1>p, <1>1, IvGcLocalStep

LEMMA IvActAdvanceGc ==
  ASSUME IvInv, NEW gc \in GarbageCollectors, AdvanceGcBoundary(gc)
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0g. IvGFactsC(gc) BY IvGFacts
<1>1. /\ gcState[gc] = ADVANCE_BOUNDARY
      /\ manifest' = manifest /\ wal' = wal /\ snapshot' = snapshot
      /\ IvWUnch /\ IvAuxUnch
      /\ gcManifest' = gcManifest /\ gcLastWalId' = gcLastWalId /\ gcType' = gcType
  BY DEF AdvanceGcBoundary, IvWUnch, IvAuxUnch, writerVars, auxVars
<1>a. /\ gcManifest[gc] # NIL /\ gcManifest[gc] \in ManifestType
      /\ gcBoundary[gc] # NIL /\ gcBoundary[gc] \in BoundaryType
      /\ boundary \in BoundaryType
      /\ gcBoundary[gc].version <= boundary.version
      /\ gcBoundary[gc].manifestId < gcManifest[gc].id
      /\ gcManifest[gc].id <= ReadLastManifest.id
  BY <1>0a, <1>0g, <1>1, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
  DEF IvBasicC, IvGFactsC, IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS, IvG_DelS, IvG_LwS, ManifestType, BoundaryType, IvGStates
<1>2. CASE gcBoundary[gc].version < boundary.version
  <2>0. gcState' = [gcState EXCEPT ![gc] = IDLE] /\ boundary' = boundary /\ gcBoundary' = gcBoundary
    BY <1>2 DEF AdvanceGcBoundary
  <2>1. IvGcUnch BY <2>0, <1>1 DEF IvGcUnch, IvWUnch, IvAuxUnch
  <2>n. /\ gcState'[gc] = IDLE /\ gcType'[gc] = gcType[gc] /\ gcLastWalId'[gc] = gcLastWalId[gc]
        /\ gcBoundary'[gc] = gcBoundary[gc] /\ gcManifest'[gc] = gcManifest[gc]
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK
  <2>c. IvGcInvS(IDLE, gcType[gc], gcLastWalId[gc], gcBoundary[gc], gcManifest[gc], ReadLastManifest, boundary, LastWalId)
    BY <1>1, <1>a, <1>0a, <1>0g, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvGFactsC, IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS, IvG_DelS, IvG_LwS, ManifestType, BoundaryType, IvGStates
  <2>t. TypeOK'
    BY <2>0, <1>1, <2>1, <2>n, <1>0a, <1>0g, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvGFactsC, TypeOK, IvGcUnch, IvGStates, BoundaryType, ManifestType
  <2>u. \A g \in GarbageCollectors \ {gc} : IvGLoc(g)
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvGLoc
  <2>p. IvGcInvS(gcState'[gc], gcType'[gc], gcLastWalId'[gc], gcBoundary'[gc], gcManifest'[gc],
                ReadLastManifest, boundary, LastWalId)
    BY <2>n, <2>c
  <2> QED BY <2>t, <2>u, <2>p, <2>1, IvGcLocalStep
<1>3. CASE gcBoundary[gc].version > boundary.version
  BY <1>3, <1>a, TLP!SMTT("r30") DEF BoundaryType
<1>4. CASE gcBoundary[gc].version = boundary.version /\ gcBoundary[gc].manifestId > boundary.manifestId
  <2> DEFINE NB == [gcBoundary[gc] EXCEPT !.version = @ + 1]
  <2>0. /\ boundary' = NB
        /\ gcBoundary' = [gcBoundary EXCEPT ![gc] = NB]
        /\ gcState' = [gcState EXCEPT ![gc] = DELETE]
    BY <1>4, <1>a, TLP!SMTT("r30") DEF AdvanceGcBoundary, BoundaryType
  <2>1. /\ NB \in BoundaryType
        /\ NB.manifestId = gcBoundary[gc].manifestId
        /\ NB.version = boundary.version + 1
    BY <1>4, <1>a DEF BoundaryType
  <2>2. TypeOK'
    BY <2>0, <2>1, <1>1, <1>0a, <1>0g, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvGFactsC, TypeOK, IvWUnch, IvAuxUnch, IvGStates
  <2>3. ReadLastManifest' = ReadLastManifest /\ LastWalId' = LastWalId
    BY <1>1, IvRLMUnch, IvLWUnch
  <2>4. \A g \in GarbageCollectors : IvGcInv(g)'
    <3> SUFFICES ASSUME NEW g \in GarbageCollectors PROVE IvGcInv(g)' OBVIOUS
    <3>1. CASE g = gc
      <4>1. IvGcInvS(DELETE, gcType[gc], gcLastWalId[gc], NB, gcManifest[gc],
                     ReadLastManifest, NB, LastWalId)
        BY <1>1, <1>a, <1>4, <2>1, <1>0a, <1>0g, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
        DEF IvBasicC, IvGFactsC, IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS, IvG_DelS, IvG_LwS, ManifestType, BoundaryType, IvGStates
      <4> QED BY <4>1, <3>1, <2>0, <2>3, <1>1, <1>0a DEF IvGcInv, IvBasicC, TypeOK
    <3>2. CASE g # gc
      <4>1. IvGFactsC(g) BY IvGFacts
      <4>2. IvGcInvS(gcState[g], gcType[g], gcLastWalId[g], gcBoundary[g], gcManifest[g],
                     ReadLastManifest, NB, LastWalId)
        BY <4>1, <2>1, <1>0a, <1>4, <1>a, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
        DEF IvGFactsC, IvBasicC, IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS, IvG_DelS, IvG_LwS, ManifestType, BoundaryType, IvGStates
      <4> QED BY <4>2, <3>2, <2>0, <2>3, <1>1, <1>0a DEF IvGcInv, IvBasicC, TypeOK
    <3> QED BY <3>1, <3>2
  <2>5. /\ boundary' \in BoundaryType
        /\ boundary'.manifestId >= boundary.manifestId
        /\ boundary'.manifestId < ReadLastManifest.id
    BY <2>0, <2>1, <1>4, <1>a, <1>0a, TLP!SMTT("r30") DEF BoundaryType, ManifestType, IvBasicC
  <2> QED BY <2>2, <2>4, <2>5, <1>1, IvBndStep
<1>5. CASE gcBoundary[gc].version = boundary.version /\ ~(gcBoundary[gc].manifestId > boundary.manifestId)
  <2>0. gcState' = [gcState EXCEPT ![gc] = DONE] /\ boundary' = boundary /\ gcBoundary' = gcBoundary
    BY <1>5, <1>a, TLP!SMTT("r30") DEF AdvanceGcBoundary, BoundaryType
  <2>1. IvGcUnch BY <2>0, <1>1 DEF IvGcUnch, IvWUnch, IvAuxUnch
  <2>n. /\ gcState'[gc] = DONE /\ gcType'[gc] = gcType[gc] /\ gcLastWalId'[gc] = gcLastWalId[gc]
        /\ gcBoundary'[gc] = gcBoundary[gc] /\ gcManifest'[gc] = gcManifest[gc]
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK
  <2>c. IvGcInvS(DONE, gcType[gc], gcLastWalId[gc], gcBoundary[gc], gcManifest[gc], ReadLastManifest, boundary, LastWalId)
    BY <1>1, <1>a, <1>0a, <1>0g, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvGFactsC, IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS, IvG_DelS, IvG_LwS, ManifestType, BoundaryType, IvGStates
  <2>t. TypeOK'
    BY <2>0, <1>1, <2>1, <2>n, <1>0a, <1>0g, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvGFactsC, TypeOK, IvGcUnch, IvGStates, BoundaryType, ManifestType
  <2>u. \A g \in GarbageCollectors \ {gc} : IvGLoc(g)
    BY <2>0, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvGLoc
  <2>p. IvGcInvS(gcState'[gc], gcType'[gc], gcLastWalId'[gc], gcBoundary'[gc], gcManifest'[gc],
                ReadLastManifest, boundary, LastWalId)
    BY <2>n, <2>c
  <2> QED BY <2>t, <2>u, <2>p, <2>1, IvGcLocalStep
<1> QED BY <1>2, <1>3, <1>4, <1>5, <1>a, TLP!SMTT("r30") DEF BoundaryType

LEMMA IvActDelManifest ==
  ASSUME IvInv, NEW gc \in GarbageCollectors, DeleteManifest(gc)
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0g. IvGFactsC(gc) BY IvGFacts
<1>1. /\ gcType[gc] = MANIFEST_GC /\ gcState[gc] = DELETE
  BY DEF DeleteManifest
<1>2. PICK id \in DOMAIN manifest :
        /\ id <= gcBoundary[gc].manifestId
        /\ manifest' = [i \in (DOMAIN manifest \ {id}) |-> manifest[i]]
        /\ boundary' = boundary /\ wal' = wal /\ snapshot' = snapshot
        /\ IvWUnch /\ IvGcVUnch /\ IvAuxUnch
  BY DEF DeleteManifest, writerVars, gcVars, auxVars, IvWUnch, IvGcVUnch, IvAuxUnch
<1>a. /\ 1 <= gcBoundary[gc].manifestId
      /\ gcBoundary[gc].manifestId <= boundary.manifestId
      /\ gcBoundary[gc] \in BoundaryType
  BY <1>0g, <1>1, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvGFactsC, IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS, IvG_DelS, IvG_LwS, ManifestType, BoundaryType, IvGStates
<1>3. id # LastManifestId
  BY <1>a, <1>2, <1>0a, TLP!SMTT("r30") DEF IvBasicC, BoundaryType
<1>4. /\ DOMAIN manifest' = DOMAIN manifest \ {id}
      /\ \A i \in DOMAIN manifest' : manifest'[i] = manifest[i]
      /\ LastManifestId' = LastManifestId
      /\ ReadLastManifest' = ReadLastManifest
      /\ IvM_Dom'
  BY <1>2, <1>3, <1>0a, IvLMDel DEF IvBasicC, IvManInv
<1>5. IvManInv'
  <2>1. IvM_Key' BY <1>4, <1>0a DEF IvBasicC, IvManInv, IvM_Key
  <2>2. IvM_Hole'
    BY <1>4, <1>a, <1>2, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvManInv, IvM_Hole, BoundaryType
  <2>3. IvM_Bnd' /\ IvM_Rep' BY <1>4, <1>2, <1>0a DEF IvBasicC, IvManInv, IvM_Bnd, IvM_Rep
  <2> QED BY <1>4, <2>1, <2>2, <2>3 DEF IvManInv
<1>6. TypeOK'
  BY <1>2, <1>4, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWUnch, IvGcVUnch, IvAuxUnch
<1> QED BY <1>2, <1>4, <1>5, <1>6, IvMStep

LEMMA IvActDelWal ==
  ASSUME IvInv, NEW gc \in GarbageCollectors, DeleteWalEntry(gc)
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0g. IvGFactsC(gc) BY IvGFacts
<1>1. /\ gcType[gc] = WAL_GC /\ gcState[gc] = DELETE
      /\ manifest' = manifest /\ boundary' = boundary /\ snapshot' = snapshot
      /\ IvWUnch /\ IvGcVUnch /\ IvAuxUnch
  BY DEF DeleteWalEntry, writerVars, gcVars, auxVars, IvWUnch, IvGcVUnch, IvAuxUnch
<1>2. PICK id \in DOMAIN wal :
        /\ DeletableWalEntry(gc, id)
        /\ wal' = [i \in (DOMAIN wal \ {id}) |-> wal[i]]
  BY DEF DeleteWalEntry
<1>a. /\ gcManifest[gc] # NIL /\ gcManifest[gc] \in ManifestType
      /\ gcManifest[gc].replayAfterWalId <= ReadLastManifest.replayAfterWalId
      /\ gcLastWalId[gc] <= LastWalId
  BY <1>0g, <1>1, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvGFactsC, IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS, IvG_DelS, IvG_LwS, ManifestType, BoundaryType, IvGStates
<1>3. /\ id < ReadLastManifest.replayAfterWalId
      /\ id < LastWalId
      /\ wal[id].kind = DATA
  BY <1>2, <1>a, <1>0a, <1>0g, TLP!SMTT("r30") DEF DeletableWalEntry, IvBasicC, IvGFactsC, ManifestType
<1>4. /\ DOMAIN wal' = DOMAIN wal \ {id}
      /\ \A i \in DOMAIN wal' : wal'[i] = wal[i]
      /\ LastWalId' = LastWalId
      /\ IvL_Max'
  BY <1>2, <1>3, <1>0a, IvLWDel DEF IvBasicC, IvWalInv
<1>5. ReadLastManifest' = ReadLastManifest /\ LastManifestId' = LastManifestId
  BY <1>1, IvRLMUnch
<1>6. /\ wState' = wState /\ wEpoch' = wEpoch /\ wManifest' = wManifest
      /\ wManifestLoad' = wManifestLoad /\ wNextWalId' = wNextWalId
      /\ wMachineData' = wMachineData /\ wReplayId' = wReplayId
      /\ gcType' = gcType /\ gcState' = gcState /\ gcLastWalId' = gcLastWalId
      /\ gcBoundary' = gcBoundary /\ gcManifest' = gcManifest
      /\ auxUsedValues' = auxUsedValues /\ auxWrittenEntries' = auxWrittenEntries
  BY <1>1 DEF IvWUnch, IvGcVUnch, IvAuxUnch
<1>7. IvManInv'
  BY <1>1, <1>5, <1>0a DEF IvBasicC, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep
<1>8. IvWalInv'
  <2>1. IvL_Rep' /\ IvL_HRange' /\ IvL_HInc' /\ IvL_Snap'
    BY <1>4, <1>5, <1>6, <1>1, <1>0a
    DEF IvBasicC, IvWalInv, IvL_Rep, IvL_HRange, IvL_HInc, IvL_Snap
  <2>2. IvL_NH' BY <1>3, <1>4, <1>5, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvWalInv, IvL_NH, ManifestType
  <2>3. IvL_DH' BY <1>4, <1>6, <1>0a DEF IvBasicC, IvWalInv, IvL_DH
  <2>4. IvL_WH' BY <1>3, <1>4, <1>5, <1>6, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvWalInv, IvL_WH, HistoryEntryType, ManifestType
  <2> QED BY <1>4, <2>1, <2>2, <2>3, <2>4 DEF IvWalInv
<1>9. \A i \in DOMAIN wal : wal[i].kind = FENCE => (i \in DOMAIN wal' /\ wal'[i] = wal[i])
  BY <1>3, <1>4, IvDist1, IvDist2, IvDist3, IvDist4
<1>10. \A u \in Writers : IvWInv(u)'
  <2> SUFFICES ASSUME NEW u \in Writers PROVE IvWInv(u)' OBVIOUS
  <2>1. IvWFactsC(u) BY IvWFacts
  <2>2. IvWInvS(wState[u], wEpoch[u], wManifest[u], wManifestLoad[u], wNextWalId[u],
                wMachineData[u], wReplayId[u], ReadLastManifest, LastWalId,
                boundary.manifestId, wal', snapshot, auxWrittenEntries)
    BY <2>1, <1>9, IvWMonoWalDel DEF IvWFactsC
  <2> QED BY <2>2, <1>1, <1>4, <1>5, <1>6 DEF IvWInv
<1>11. \A g \in GarbageCollectors : IvGcInv(g)'
  BY <1>1, <1>4, <1>5, <1>6, <1>0a DEF IvBasicC, IvGcInv
<1>12. \A u \in Writers : /\ IvOwn(u)' = IvOwn(u)
                          /\ IvLivePre(u)' = IvLivePre(u)
                          /\ IvLivePost(u)' = IvLivePost(u)
                          /\ IvNext(u)' = IvNext(u)
  BY <1>1, <1>5, <1>6 DEF IvOwn, IvLivePre, IvLivePost, IvNext
<1>13. IvPairInv'
  BY <1>4, <1>5, <1>6, <1>12, <1>0a DEF IvBasicC, IvPairInv, IvP_Uniq, IvP_Pre, IvP_Post, IvP_Ex
<1>14. TypeOK'
  BY <1>1, <1>2, <1>4, <1>6, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK
<1> QED BY <1>7, <1>8, <1>10, <1>11, <1>13, <1>14 DEF IvInv

LEMMA IvActDelSnap ==
  ASSUME IvInv, NEW gc \in GarbageCollectors, DeleteSnapshot(gc)
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0g. IvGFactsC(gc) BY IvGFacts
<1>1. /\ gcType[gc] = WAL_GC /\ gcState[gc] = DELETE
  BY DEF DeleteSnapshot
<1>2. PICK id \in DOMAIN snapshot :
        /\ DeletableSnapshot(gc, id)
        /\ snapshot' = [i \in (DOMAIN snapshot \ {id}) |-> snapshot[i]]
        /\ manifest' = manifest /\ boundary' = boundary /\ wal' = wal
        /\ IvWUnch /\ IvGcVUnch /\ IvAuxUnch
  BY DEF DeleteSnapshot, writerVars, gcVars, auxVars, IvWUnch, IvGcVUnch, IvAuxUnch
<1>a. /\ gcManifest[gc] # NIL /\ gcManifest[gc] \in ManifestType
      /\ gcManifest[gc].replayAfterWalId <= ReadLastManifest.replayAfterWalId
  BY <1>0g, <1>1, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvGFactsC, IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS, IvG_DelS, IvG_LwS, ManifestType, BoundaryType, IvGStates
<1>3. id < ReadLastManifest.replayAfterWalId - 1
  BY <1>2, <1>a, <1>0a, TLP!SMTT("r30") DEF DeletableSnapshot, IvBasicC, ManifestType
<1>4. \A k \in DOMAIN snapshot : k >= ReadLastManifest.replayAfterWalId - 1 =>
         (k \in DOMAIN snapshot' /\ snapshot'[k] = snapshot[k])
  BY <1>2, <1>3, <1>0a, TLP!SMTT("r30") DEF IvBasicC, ManifestType
<1>5. ReadLastManifest' = ReadLastManifest /\ LastManifestId' = LastManifestId /\ LastWalId' = LastWalId
  BY <1>2, IvRLMUnch, IvLWUnch
<1>6. /\ wState' = wState /\ wEpoch' = wEpoch /\ wManifest' = wManifest
      /\ wManifestLoad' = wManifestLoad /\ wNextWalId' = wNextWalId
      /\ wMachineData' = wMachineData /\ wReplayId' = wReplayId
      /\ gcType' = gcType /\ gcState' = gcState /\ gcLastWalId' = gcLastWalId
      /\ gcBoundary' = gcBoundary /\ gcManifest' = gcManifest
      /\ auxUsedValues' = auxUsedValues /\ auxWrittenEntries' = auxWrittenEntries
  BY <1>2 DEF IvWUnch, IvGcVUnch, IvAuxUnch
<1>7. IvManInv'
  BY <1>2, <1>5, <1>0a DEF IvBasicC, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep
<1>8. IvWalInv'
  <2>1. IvL_Max' /\ IvL_Rep' /\ IvL_NH' /\ IvL_HRange' /\ IvL_HInc' /\ IvL_DH' /\ IvL_WH'
    BY <1>2, <1>5, <1>6, <1>0a
    DEF IvBasicC, IvWalInv, IvL_Max, IvL_Rep, IvL_NH, IvL_HRange, IvL_HInc, IvL_DH, IvL_WH
  <2>2. IvL_Snap'
    BY <1>4, <1>5, <1>6, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvWalInv, IvL_Snap
  <2> QED BY <2>1, <2>2 DEF IvWalInv
<1>10. \A u \in Writers : IvWInv(u)'
  <2> SUFFICES ASSUME NEW u \in Writers PROVE IvWInv(u)' OBVIOUS
  <2>1. IvWFactsC(u) BY IvWFacts
  <2>2. IvWInvS(wState[u], wEpoch[u], wManifest[u], wManifestLoad[u], wNextWalId[u],
                wMachineData[u], wReplayId[u], ReadLastManifest, LastWalId,
                boundary.manifestId, wal, snapshot', auxWrittenEntries)
    BY <2>1, <1>4, <1>0a, IvWMonoSnap DEF IvWFactsC, IvBasicC
  <2> QED BY <2>2, <1>2, <1>5, <1>6 DEF IvWInv
<1>11. \A g \in GarbageCollectors : IvGcInv(g)'
  BY <1>2, <1>5, <1>6, <1>0a DEF IvBasicC, IvGcInv
<1>12. \A u \in Writers : /\ IvOwn(u)' = IvOwn(u)
                          /\ IvLivePre(u)' = IvLivePre(u)
                          /\ IvLivePost(u)' = IvLivePost(u)
                          /\ IvNext(u)' = IvNext(u)
  BY <1>2, <1>5, <1>6 DEF IvOwn, IvLivePre, IvLivePost, IvNext
<1>13. IvPairInv'
  BY <1>5, <1>6, <1>12, <1>0a DEF IvBasicC, IvPairInv, IvP_Uniq, IvP_Pre, IvP_Post, IvP_Ex
<1>14. TypeOK'
  BY <1>2, <1>6, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK
<1> QED BY <1>7, <1>8, <1>10, <1>11, <1>13, <1>14 DEF IvInv

\* ---------------- other writers under global changes ----------------

LEMMA IvWOtherBump ==
  ASSUME NEW st \in IvWStates, NEW ep \in Nat, NEW man \in ManifestType \cup {NIL},
         NEW ld \in IvLdType, NEW nx, NEW md, NEW rid,
         NEW lm \in ManifestType, NEW lm2 \in ManifestType, NEW lw, NEW bmid,
         NEW wl, NEW sn, NEW hist,
         lm2.id > lm.id, lm2.writerEpoch > lm.writerEpoch,
         lm2.replayAfterWalId = lm.replayAfterWalId,
         IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl, sn, hist)
  PROVE /\ IvWInvS(st, ep, man, ld, nx, md, rid, lm2, lw, bmid, wl, sn, hist)
        /\ ~IvOwnS(st, man, ep, lm2)
        /\ IvLivePreS(st, man, ep, ld, lm2, bmid) => IvLivePreS(st, man, ep, ld, lm, bmid)
        /\ IvLivePostS(st, man, ep, ld, lm2) => IvLivePostS(st, man, ep, ld, lm)
  BY IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType

LEMMA IvWOtherCommit ==
  ASSUME NEW st \in IvWStates, NEW ep \in Nat, NEW man \in ManifestType \cup {NIL},
         NEW ld \in IvLdType, NEW nx, NEW md, NEW rid,
         NEW lm \in ManifestType, NEW lm2 \in ManifestType, NEW lw, NEW bmid,
         NEW wl, NEW sn, NEW hist,
         lm2.id > lm.id, lm2.writerEpoch = lm.writerEpoch,
         lm.replayAfterWalId <= lm2.replayAfterWalId,
         ~IvOwnS(st, man, ep, lm),
         IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl, sn, hist)
  PROVE /\ IvWInvS(st, ep, man, ld, nx, md, rid, lm2, lw, bmid, wl, sn, hist)
        /\ ~IvOwnS(st, man, ep, lm2)
        /\ IvLivePreS(st, man, ep, ld, lm2, bmid) => IvLivePreS(st, man, ep, ld, lm, bmid)
        /\ IvLivePostS(st, man, ep, ld, lm2) => IvLivePostS(st, man, ep, ld, lm)
  BY IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType

LEMMA IvOwnPostLive ==
  ASSUME NEW st \in IvWStates, NEW ep \in Nat, NEW man \in ManifestType \cup {NIL},
         NEW ld \in IvLdType, NEW nx, NEW md, NEW rid,
         NEW lm \in ManifestType, NEW lw, NEW bmid, NEW wl, NEW sn, NEW hist,
         IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl, sn, hist),
         IvOwnS(st, man, ep, lm), st \in IvPost
  PROVE IvLivePostS(st, man, ep, ld, lm) /\ IvNextS(st, nx) = lw + 1
  BY IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType

LEMMA IvWOtherAppend ==
  ASSUME NEW st \in IvWStates, NEW ep \in Nat, NEW man \in ManifestType \cup {NIL},
         NEW ld \in IvLdType, NEW nx \in Nat, NEW md \in Seq(Values), NEW rid \in Nat,
         NEW lm \in ManifestType, NEW lw \in Nat, NEW bmid, NEW wl, NEW wl2, NEW sn,
         NEW hist \in Seq(HistoryEntryType), NEW v,
         \A i \in DOMAIN wl : i <= lw,
         \A i \in DOMAIN wl : i \in DOMAIN wl2 /\ wl2[i] = wl[i],
         ~(IvLivePostS(st, man, ep, ld, lm) /\ IvNextS(st, nx) = lw + 1),
         IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl, sn, hist)
  PROVE IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw + 1, bmid, wl2, sn,
                Append(hist, [walId |-> lw + 1, value |-> v]))
<1> DEFINE hist2 == Append(hist, [walId |-> lw + 1, value |-> v])
<1>1. (\/ st \in {READY, COMMIT_SNAPSHOT}
       \/ st = VALIDATE_AFTER_REPLAY /\ IvWillPassS(man, ep, ld, lm)) => IvHPh(md, nx, hist2)
  <2> SUFFICES ASSUME \/ st \in {READY, COMMIT_SNAPSHOT}
                      \/ st = VALIDATE_AFTER_REPLAY /\ IvWillPassS(man, ep, ld, lm)
               PROVE IvHPh(md, nx, hist2)
    OBVIOUS
  <2>1. IvHPh(md, nx, hist) BY DEF IvWInvS, IvW_HistS
  <2>2. IvLivePostS(st, man, ep, ld, lm) BY DEF IvLivePostS
  <2>3. IvNextS(st, nx) = nx BY IvDist1, IvDist2, IvDist3, IvDist4 DEF IvNextS
  <2>4. nx <= lw + 1 BY <2>2, <2>3, TLP!SMTT("r30") DEF IvWInvS, IvW_FrontS
  <2> QED BY <2>1, <2>4, IvHPAppH
<1>2. ~(IvOwnS(st, man, ep, lm) /\ st \in IvPost)
  BY IvOwnPostLive
<1> QED BY <1>1, <1>2, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType

LEMMA IvWOtherFence ==
  ASSUME NEW st \in IvWStates, NEW ep \in Nat, NEW man \in ManifestType \cup {NIL},
         NEW ld \in IvLdType, NEW nx \in Nat, NEW md, NEW rid,
         NEW lm \in ManifestType, NEW lw \in Nat, NEW bmid, NEW wl, NEW wl2, NEW sn, NEW hist,
         NEW lw2 \in Nat,
         lw <= lw2, lw2 <= lw + 1,
         lw2 = lw + 1 => (lw + 1 \in DOMAIN wl2 /\ wl2[lw + 1].kind = FENCE),
         \A i \in DOMAIN wl : i \in DOMAIN wl2 /\ wl2[i] = wl[i],
         lw2 = lw + 1 => ~(IvOwnS(st, man, ep, lm) /\ st \in IvPost),
         IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw, bmid, wl, sn, hist)
  PROVE IvWInvS(st, ep, man, ld, nx, md, rid, lm, lw2, bmid, wl2, sn, hist)
  BY IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType

\* ---------------- writer actions with global effects ----------------

LEMMA IvWFSucc ==
  ASSUME IvInv, NEW w \in Writers,
         wState[w] = WRITE_FENCE,
         wNextWalId[w] \notin DOMAIN wal,
         wal' = IvAdd(wal, wNextWalId[w], [kind |-> FENCE, epoch |-> wEpoch[w]]),
         wState' = [wState EXCEPT ![w] = VALIDATE_BEFORE_REPLAY],
         manifest' = manifest, snapshot' = snapshot, boundary' = boundary,
         IvGcVUnch, IvAuxUnch,
         wEpoch' = wEpoch, wManifest' = wManifest, wManifestLoad' = wManifestLoad,
         wNextWalId' = wNextWalId, wMachineData' = wMachineData, wReplayId' = wReplayId
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0b. IvWFactsC(w) BY IvWFacts
<1>0. /\ gcType' = gcType /\ gcState' = gcState /\ gcLastWalId' = gcLastWalId
      /\ gcBoundary' = gcBoundary /\ gcManifest' = gcManifest
      /\ auxUsedValues' = auxUsedValues /\ auxWrittenEntries' = auxWrittenEntries
  BY DEF IvGcVUnch, IvAuxUnch
<1> DEFINE n == wNextWalId[w]
<1> DEFINE FE == [kind |-> FENCE, epoch |-> wEpoch[w]]
<1> DEFINE LW2 == IF n > LastWalId THEN n ELSE LastWalId
<1>3. /\ n <= LastWalId + 1
      /\ wManifestLoad[w] = IvResetLoad
      /\ wManifest[w].writerEpoch = wEpoch[w]
      /\ wManifest[w] # NIL /\ wManifest[w] \in ManifestType
      /\ n \in Nat /\ wEpoch[w] \in Nat
  BY <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
  DEF IvWFactsC, IvWInvS, IvW_NxAS, IvW_ResetS, IvW_EpEqS, IvW_NilS, IvActive, IvValidate
<1>1. /\ DOMAIN wal' = DOMAIN wal \cup {n}
      /\ wal'[n] = FE
      /\ \A i \in DOMAIN wal : wal'[i] = wal[i]
      /\ LastWalId' = LW2
      /\ IvL_Max'
  BY <1>0a, <1>3, IvLWAdd DEF IvBasicC, IvWalInv
<1>2. ReadLastManifest' = ReadLastManifest /\ LastManifestId' = LastManifestId BY IvRLMUnch
<1>4. IvOwn(w) => n = LastWalId + 1
  <2> SUFFICES ASSUME IvOwn(w) PROVE n = LastWalId + 1 OBVIOUS
  <2>1. ReadLastManifest.replayAfterWalId <= n
    BY <1>0b, IvDist1, IvDist2, IvDist3, IvDist4 DEF IvWFactsC, IvWInvS, IvO_RepS, IvOwn, IvPreSt
  <2>2. \A i \in ReadLastManifest.replayAfterWalId..LastWalId : i \in DOMAIN wal
    BY <1>0a DEF IvBasicC, IvWalInv, IvL_NH
  <2> QED BY <2>1, <2>2, <1>3, <1>0a, TLP!SMTT("r30") DEF IvBasicC, ManifestType
<1>5. n = LastWalId + 1 => \A u \in Writers \ {w} : ~(IvOwn(u) /\ wState[u] \in IvPost)
  <2> SUFFICES ASSUME n = LastWalId + 1, NEW u \in Writers \ {w}, IvOwn(u), wState[u] \in IvPost
               PROVE FALSE
    OBVIOUS
  <2>1. ~IvOwn(w) BY <1>0a DEF IvBasicC, IvPairInv, IvP_Uniq
  <2>2. IvLivePre(w) BY DEF IvLivePre, IvLivePreS
  <2>3. IvNext(w) = n BY IvDist1, IvDist2, IvDist3, IvDist4 DEF IvNext, IvNextS
  <2>4. IvNext(w) <= LastWalId BY <2>1, <2>2, <1>0a DEF IvBasicC, IvPairInv, IvP_Pre
  <2> QED BY <2>3, <2>4, <1>0a DEF IvBasicC
<1>6. TypeOK'
  BY <1>0, <1>1, <1>3, <1>0a, SentinelDomain, TLP!SMTT("r30")
  DEF IvBasicC, TypeOK, WALObjectType, FenceObjectType
<1>7. IvManInv'
  BY <1>2, <1>0a DEF IvBasicC, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep
<1>8. IvWalInv'
  <2>0. \A i \in 1..Len(auxWrittenEntries) : auxWrittenEntries[i].walId \in Nat
    BY <1>0a, IvHTyp DEF IvBasicC, TypeOK
  <2>1a. IvL_Rep'
    BY <1>1, <1>2, <1>3, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvWalInv, IvL_Rep, ManifestType
  <2>1b. IvL_HRange'
    BY <2>0, <1>0, <1>1, <1>3, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvWalInv, IvL_HRange
  <2>1c. IvL_HInc' BY <1>0, <1>0a DEF IvBasicC, IvWalInv, IvL_HInc
  <2>1d. IvL_Snap' BY <1>0, <1>2, <1>0a DEF IvBasicC, IvWalInv, IvL_Snap
  <2>1. IvL_Rep' /\ IvL_HRange' /\ IvL_HInc' /\ IvL_Snap' BY <2>1a, <2>1b, <2>1c, <2>1d
  <2>2. IvL_NH'
    BY <1>1, <1>2, <1>3, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvWalInv, IvL_NH, ManifestType
  <2>3. IvL_DH'
    BY <1>0, <1>1, <1>0a, IvDist1, IvDist2, IvDist3, IvDist4, TLP!SMTT("r30") DEF IvBasicC, IvWalInv, IvL_DH
  <2>4. IvL_WH'
    BY <1>0, <1>1, <1>2, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvWalInv, IvL_WH
  <2> QED BY <1>1, <2>1, <2>2, <2>3, <2>4 DEF IvWalInv
<1>9. \A g \in GarbageCollectors : IvGcInv(g)'
  <2> SUFFICES ASSUME NEW g \in GarbageCollectors PROVE IvGcInv(g)' OBVIOUS
  <2>1. IvGFactsC(g) BY IvGFacts
  <2>2. IvGcInvS(gcState[g], gcType[g], gcLastWalId[g], gcBoundary[g], gcManifest[g],
                 ReadLastManifest, boundary, LW2)
    BY <2>1, <1>0a, <1>3, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvGFactsC, IvBasicC, IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS, IvG_DelS, IvG_LwS, ManifestType, BoundaryType, IvGStates
  <2> QED BY <2>2, <1>0, <1>1, <1>2 DEF IvGcInv
<1>10. \A u \in Writers \ {w} :
          /\ IvWInv(u)'
          /\ IvOwn(u)' <=> IvOwn(u)
          /\ IvLivePre(u)' <=> IvLivePre(u)
          /\ IvLivePost(u)' <=> IvLivePost(u)
          /\ IvNext(u)' = IvNext(u)
          /\ wState'[u] = wState[u]
  <2> SUFFICES ASSUME NEW u \in Writers \ {w}
               PROVE /\ IvWInv(u)'
                     /\ IvOwn(u)' <=> IvOwn(u)
                     /\ IvLivePre(u)' <=> IvLivePre(u)
                     /\ IvLivePost(u)' <=> IvLivePost(u)
                     /\ IvNext(u)' = IvNext(u)
                     /\ wState'[u] = wState[u]
    OBVIOUS
  <2>1. IvWFactsC(u) BY IvWFacts
  <2>2. wState'[u] = wState[u] BY <1>0a DEF IvBasicC, TypeOK
  <2>3. /\ LastWalId <= LW2 /\ LW2 <= LastWalId + 1 /\ LW2 \in Nat
        /\ LW2 = LastWalId + 1 => (LastWalId + 1 \in DOMAIN wal' /\ wal'[LastWalId + 1].kind = FENCE)
        /\ \A i \in DOMAIN wal : i \in DOMAIN wal' /\ wal'[i] = wal[i]
        /\ LW2 = LastWalId + 1 => ~(IvOwnS(wState[u], wManifest[u], wEpoch[u], ReadLastManifest)
                                     /\ wState[u] \in IvPost)
    BY <1>0a, <1>1, <1>3, <1>5, TLP!SMTT("r30") DEF IvBasicC, IvOwn
  <2>4. IvWInvS(wState[u], wEpoch[u], wManifest[u], wManifestLoad[u], wNextWalId[u], wMachineData[u], wReplayId[u], ReadLastManifest, LW2,
                boundary.manifestId, wal', snapshot, auxWrittenEntries)
    BY <2>1, <2>3, <1>0a, IvWOtherFence DEF IvWFactsC, IvBasicC
  <2> QED BY <2>2, <2>4, <1>0, <1>1, <1>2 DEF IvWInv, IvOwn, IvLivePre, IvLivePost, IvNext
<1>11. /\ IvWInv(w)'
       /\ IvOwn(w)' <=> IvOwn(w)
       /\ ~IvLivePre(w)'
       /\ IvLivePost(w)' <=> IvOwn(w)
       /\ IvNext(w)' = n + 1
       /\ wState'[w] \in IvPost
  <2>1. wState'[w] = VALIDATE_BEFORE_REPLAY BY <1>0a DEF IvBasicC, TypeOK
  <2>2. IvWInvS(VALIDATE_BEFORE_REPLAY, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], wMachineData[w], wReplayId[w],
                ReadLastManifest, LW2, boundary.manifestId, wal', snapshot, auxWrittenEntries)
    BY <1>0a, <1>0b, <1>1, <1>3, <1>4, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType, IvOwn
  <2>3. IvOwnS(VALIDATE_BEFORE_REPLAY, wManifest[w], wEpoch[w], ReadLastManifest) <=> IvOwn(w)
    BY IvDist1, IvDist2, IvDist3, IvDist4 DEF IvOwn, IvOwnS, IvActive
  <2>4. ~IvLivePreS(VALIDATE_BEFORE_REPLAY, wManifest[w], wEpoch[w], wManifestLoad[w], ReadLastManifest, boundary.manifestId)
    BY IvDist1, IvDist2, IvDist3, IvDist4 DEF IvLivePreS
  <2>5. IvLivePostS(VALIDATE_BEFORE_REPLAY, wManifest[w], wEpoch[w], wManifestLoad[w], ReadLastManifest) <=> IvOwn(w)
    BY <2>3, IvDist1, IvDist2, IvDist3, IvDist4 DEF IvLivePostS
  <2>6. IvNextS(VALIDATE_BEFORE_REPLAY, n) = n + 1 BY DEF IvNextS
  <2>7. IvWInv(w)' BY <2>1, <2>2, <1>0, <1>1, <1>2 DEF IvWInv
  <2>8. IvOwn(w)' <=> IvOwn(w) BY <2>1, <2>3, <1>2 DEF IvOwn
  <2>9. ~IvLivePre(w)' BY <2>1, <2>4, <1>2 DEF IvLivePre
  <2>10. IvLivePost(w)' <=> IvOwn(w) BY <2>1, <2>5, <1>2 DEF IvLivePost
  <2>11. IvNext(w)' = n + 1 BY <2>1, <2>6 DEF IvNext
  <2>12. wState'[w] \in IvPost BY <2>1 DEF IvPost
  <2> QED BY <2>7, <2>8, <2>9, <2>10, <2>11, <2>12
<1>12. IvPairInv'
  <2>1. \A u \in Writers : IvOwn(u)' <=> IvOwn(u) BY <1>10, <1>11
  <2>2. IvP_Uniq' BY <2>1, <1>0a DEF IvBasicC, IvPairInv, IvP_Uniq
  <2>3. IvP_Ex' BY <2>1, <1>2, <1>0a DEF IvBasicC, IvPairInv, IvP_Ex
  <2>4. IvP_Pre'
    <3> SUFFICES ASSUME NEW u \in Writers, NEW o \in Writers,
                        IvLivePre(u)', ~IvOwn(u)', IvOwn(o)', wState'[o] \in IvPost
                 PROVE IvNext(u)' <= LastWalId'
      BY DEF IvP_Pre
    <3>1. u # w BY <1>11
    <3>2. IvLivePre(u) /\ ~IvOwn(u) /\ IvNext(u)' = IvNext(u) BY <1>10, <3>1, <2>1
    <3>3. IvOwn(o) BY <2>1
    <3>4. CASE o = w
      <4>1. n = LastWalId + 1 BY <3>3, <3>4, <1>4
      <4>2. IvWFactsC(u) BY IvWFacts
      <4>3. IvNext(u) <= LastWalId + 1
        BY <3>2, <4>2, <1>0a, IvDist1, IvDist2, IvDist3, IvDist4, TLP!SMTT("r30")
        DEF IvLivePre, IvLivePreS, IvNext, IvNextS, IvWFactsC, IvWInvS, IvW_NxAS, IvW_NxBS, IvBasicC
      <4> QED BY <4>1, <4>3, <3>2, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC
    <3>5. CASE o # w
      <4>0. IvWFactsC(u) BY IvWFacts
      <4>0b. IvNext(u) \in Nat BY <4>0, TLP!SMTT("r30") DEF IvWFactsC, IvNext, IvNextS
      <4>1. wState[o] \in IvPost BY <1>10, <3>5
      <4>2. IvNext(u) <= LastWalId BY <3>2, <3>3, <4>1, <1>0a DEF IvBasicC, IvPairInv, IvP_Pre
      <4> QED BY <4>0b, <4>2, <3>2, <1>1, <1>0a, <1>3, TLP!SMTT("r30") DEF IvBasicC
    <3> QED BY <3>4, <3>5
  <2>5. IvP_Post'
    <3> SUFFICES ASSUME NEW x \in Writers, NEW y \in Writers,
                        IvLivePost(x)', IvLivePost(y)',
                        IvNext(x)' = LastWalId' + 1, IvNext(y)' = LastWalId' + 1
                 PROVE x = y
      BY DEF IvP_Post
    <3>1. \A z \in Writers \ {w} : IvLivePost(z) => IvNext(z) <= LastWalId + 1
      <4> SUFFICES ASSUME NEW z \in Writers \ {w}, IvLivePost(z) PROVE IvNext(z) <= LastWalId + 1
        OBVIOUS
      <4>1. IvWFactsC(z) BY IvWFacts
      <4> QED BY <4>1, <1>0a, TLP!SMTT("r30")
              DEF IvWFactsC, IvWInvS, IvW_FrontS, IvLivePost, IvNext, IvBasicC
    <3>2. CASE n = LastWalId + 1
      <4>1. LastWalId' = LastWalId + 1 BY <3>2, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC
      <4>2. x = w
        <5> SUFFICES ASSUME x # w PROVE FALSE OBVIOUS
        <5>1. IvLivePost(x) /\ IvNext(x)' = IvNext(x) BY <1>10
        <5> QED BY <5>1, <3>1, <4>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC
      <4>3. y = w
        <5> SUFFICES ASSUME y # w PROVE FALSE OBVIOUS
        <5>1. IvLivePost(y) /\ IvNext(y)' = IvNext(y) BY <1>10
        <5> QED BY <5>1, <3>1, <4>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC
      <4> QED BY <4>2, <4>3
    <3>3. CASE n # LastWalId + 1
      <4>1. LastWalId' = LastWalId BY <3>3, <1>1, <1>3, <1>0a, TLP!SMTT("r30") DEF IvBasicC
      <4>2. ~IvOwn(w) BY <3>3, <1>4
      <4>3. x # w /\ y # w BY <4>2, <1>11
      <4>4. IvLivePost(x) /\ IvNext(x) = LastWalId + 1 /\ IvLivePost(y) /\ IvNext(y) = LastWalId + 1
        BY <4>1, <4>3, <1>10
      <4> QED BY <4>4, <1>0a DEF IvBasicC, IvPairInv, IvP_Post
    <3> QED BY <3>2, <3>3
  <2> QED BY <2>2, <2>3, <2>4, <2>5 DEF IvPairInv
<1>13. \A u \in Writers : IvWInv(u)' BY <1>10, <1>11
<1> QED BY <1>6, <1>7, <1>8, <1>9, <1>12, <1>13 DEF IvInv


LEMMA IvAppSucc ==
  ASSUME IvInv, NEW w \in Writers, NEW v \in Values,
         wState[w] = READY,
         wNextWalId[w] \notin DOMAIN wal,
         wal' = IvAdd(wal, wNextWalId[w], [kind |-> DATA, epoch |-> wEpoch[w], value |-> v]),
         wNextWalId' = [wNextWalId EXCEPT ![w] = @ + 1],
         wMachineData' = [wMachineData EXCEPT ![w] = Append(@, v)],
         auxUsedValues' = auxUsedValues \union {v},
         auxWrittenEntries' = Append(auxWrittenEntries, [walId |-> wNextWalId[w], value |-> v]),
         wState' = wState,
         manifest' = manifest, snapshot' = snapshot, boundary' = boundary, IvGcVUnch,
         wEpoch' = wEpoch, wManifest' = wManifest, wManifestLoad' = wManifestLoad,
         wReplayId' = wReplayId
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0b. IvWFactsC(w) BY IvWFacts
<1>0. /\ gcType' = gcType /\ gcState' = gcState /\ gcLastWalId' = gcLastWalId
      /\ gcBoundary' = gcBoundary /\ gcManifest' = gcManifest
  BY DEF IvGcVUnch
<1> DEFINE n == wNextWalId[w]
<1> DEFINE DE == [kind |-> DATA, epoch |-> wEpoch[w], value |-> v]
<1> DEFINE HE == [walId |-> n, value |-> v]
<1> DEFINE hist == auxWrittenEntries
<1>1. n = LastWalId + 1 /\ n \in Nat /\ wEpoch[w] \in Nat
  BY <1>0b, <1>0a, IvDist1, IvDist2, IvDist3, IvDist4, TLP!SMTT("r30")
  DEF IvWFactsC, IvWInvS, IvW_FrontS, IvLivePostS, IvNextS, IvBasicC
<1>2. /\ DOMAIN wal' = DOMAIN wal \cup {n}
      /\ wal'[n] = DE
      /\ \A i \in DOMAIN wal : wal'[i] = wal[i]
      /\ LastWalId' = n
      /\ IvL_Max'
  <2>1. /\ DOMAIN wal' = DOMAIN wal \cup {n}
        /\ wal'[n] = DE
        /\ \A i \in DOMAIN wal : wal'[i] = wal[i]
        /\ LastWalId' = IF n > LastWalId THEN n ELSE LastWalId
        /\ IvL_Max'
    BY <1>0a, <1>1, IvLWAdd DEF IvBasicC, IvWalInv
  <2> QED BY <2>1, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC
<1>3. ReadLastManifest' = ReadLastManifest /\ LastManifestId' = LastManifestId BY IvRLMUnch
<1>4. /\ \A i \in 1..Len(hist) : hist[i].walId <= LastWalId /\ hist[i].walId >= 1
      /\ hist \in Seq(HistoryEntryType)
  BY <1>0a DEF IvBasicC, IvWalInv, IvL_HRange
<1>5. /\ IvHPh(wMachineData[w], n, hist)
      /\ Len(wMachineData[w]) = Len(hist)
  <2>1. IvHPh(wMachineData[w], n, hist) BY <1>0b, IvDist1, IvDist2, IvDist3, IvDist4 DEF IvWFactsC, IvWInvS, IvW_HistS
  <2>2. \A i \in 1..Len(hist) : hist[i].walId < n BY <1>4, <1>1, <1>0a, IvHTyp, TLP!SMTT("r30") DEF IvBasicC
  <2> QED BY <2>1, <2>2, <1>4, <1>1, <1>0b, IvHPFull DEF IvWFactsC
<1>6. \A u \in Writers \ {w} : ~(IvLivePost(u) /\ IvNext(u) = LastWalId + 1)
  <2>1. IvLivePost(w) /\ IvNext(w) = LastWalId + 1
    BY <1>1, IvDist1, IvDist2, IvDist3, IvDist4 DEF IvLivePost, IvLivePostS, IvNext, IvNextS
  <2> QED BY <2>1, <1>0a DEF IvBasicC, IvPairInv, IvP_Post
<1>7. TypeOK'
  <2>0. DE \in WALObjectType BY <1>1 DEF WALObjectType, DataObjectType
  <2>1. \A id \in DOMAIN wal' : id \in Nat /\ wal'[id] \in WALObjectType
    BY <2>0, <1>1, <1>2, <1>0a DEF IvBasicC, TypeOK
  <2>2. auxWrittenEntries' \in Seq(HistoryEntryType)
    <3>1. HE \in HistoryEntryType BY <1>1 DEF HistoryEntryType
    <3> QED BY <3>1, <1>4
  <2>3. Append(wMachineData[w], v) \in Seq(Values) BY <1>0b DEF IvWFactsC
  <2>4. wMachineData' \in [Writers -> MachineDataType]
    BY <2>3, <1>0a DEF IvBasicC, TypeOK, MachineDataType
  <2>5. wNextWalId' \in [Writers -> Nat] BY <1>1, <1>0a DEF IvBasicC, TypeOK
  <2>6. auxUsedValues' \in SUBSET Values BY <1>0a DEF IvBasicC, TypeOK
  <2> QED BY <2>1, <2>2, <2>4, <2>5, <2>6, <1>0, <1>0a DEF IvBasicC, TypeOK
<1>8. IvManInv'
  BY <1>3, <1>0a DEF IvBasicC, IvManInv, IvM_Dom, IvM_Key, IvM_Hole, IvM_Bnd, IvM_Rep
<1>9. IvWalInv'
  <2>a. /\ Len(auxWrittenEntries') = Len(hist) + 1
        /\ auxWrittenEntries'[Len(hist) + 1] = HE
        /\ \A i \in 1..Len(hist) : auxWrittenEntries'[i] = hist[i]
    BY <1>4
  <2>1. IvL_Rep' BY <1>2, <1>3, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvWalInv, IvL_Rep, ManifestType
  <2>2. IvL_NH' BY <1>2, <1>3, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvWalInv, IvL_NH, ManifestType
  <2>b. \A i \in 1..Len(hist) : hist[i].walId \in Nat BY <1>4, IvHTyp
  <2>c. Len(hist) \in Nat /\ Len(auxWrittenEntries') = Len(hist) + 1 BY <1>4, <2>a
  <2>3. IvL_HRange'
    <3> SUFFICES ASSUME NEW i \in 1..Len(auxWrittenEntries')
                 PROVE 1 <= auxWrittenEntries'[i].walId /\ auxWrittenEntries'[i].walId <= LastWalId'
      BY DEF IvL_HRange
    <3>1. CASE i = Len(hist) + 1 BY <3>1, <2>a, <1>2, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC
    <3>2. CASE i # Len(hist) + 1
      <4>1. i \in 1..Len(hist) BY <3>2, <2>c, TLP!SMTT("r30")
      <4> QED BY <4>1, <2>a, <2>b, <1>4, <1>2, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC
    <3> QED BY <3>1, <3>2
  <2>4. IvL_HInc'
    <3> SUFFICES ASSUME NEW i \in 1..Len(auxWrittenEntries'), NEW k \in 1..Len(auxWrittenEntries'), i < k
                 PROVE auxWrittenEntries'[i].walId < auxWrittenEntries'[k].walId
      BY DEF IvL_HInc
    <3>1. i \in 1..Len(hist) BY <2>c, TLP!SMTT("r30")
    <3>2. auxWrittenEntries'[i] = hist[i] /\ hist[i].walId <= LastWalId /\ hist[i].walId \in Nat
      BY <3>1, <2>a, <2>b, <1>4
    <3>3. CASE k = Len(hist) + 1 BY <3>3, <3>2, <2>a, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC
    <3>4. CASE k # Len(hist) + 1
      <4>1. k \in 1..Len(hist) BY <3>4, <2>c, TLP!SMTT("r30")
      <4> QED BY <4>1, <3>1, <2>a, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvWalInv, IvL_HInc
    <3> QED BY <3>3, <3>4
  <2>5. IvL_DH'
    BY <2>a, <1>2, <1>1, <1>0a, IvDist1, IvDist2, IvDist3, IvDist4, TLP!SMTT("r30") DEF IvBasicC, IvWalInv, IvL_DH
  <2>6. IvL_WH'
    BY <2>a, <1>2, <1>3, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvWalInv, IvL_WH
  <2>7. IvL_Snap'
    <3>1. CASE ReadLastManifest.replayAfterWalId = 1
      BY <3>1, <1>3 DEF IvL_Snap
    <3>2. CASE ReadLastManifest.replayAfterWalId # 1
      <4> DEFINE R == ReadLastManifest.replayAfterWalId
      <4>1. R - 1 \in DOMAIN snapshot /\ IvHPh(snapshot[R - 1], R, hist)
        BY <3>2, <1>0a DEF IvBasicC, IvWalInv, IvL_Snap
      <4>2. snapshot[R - 1] \in Seq(Values) BY <4>1, <1>0a DEF IvBasicC, TypeOK
      <4>3. R \in Int /\ n >= R BY <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, ManifestType
      <4>4. IvHPh(snapshot[R - 1], R, Append(hist, HE))
        BY <4>1, <4>2, <4>3, <1>4, <1>1, IvHPAppH
      <4> QED BY <4>1, <4>4, <1>3 DEF IvL_Snap
    <3> QED BY <3>1, <3>2
  <2> QED BY <1>2, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF IvWalInv
<1>10. \A g \in GarbageCollectors : IvGcInv(g)'
  <2> SUFFICES ASSUME NEW g \in GarbageCollectors PROVE IvGcInv(g)' OBVIOUS
  <2>1. IvGFactsC(g) BY IvGFacts
  <2>2. IvGcInvS(gcState[g], gcType[g], gcLastWalId[g], gcBoundary[g], gcManifest[g],
                 ReadLastManifest, boundary, n)
    BY <2>1, <1>0a, <1>1, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvGFactsC, IvBasicC, IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS, IvG_DelS, IvG_LwS, ManifestType, BoundaryType, IvGStates
  <2> QED BY <2>2, <1>0, <1>2, <1>3 DEF IvGcInv
<1>11. \A u \in Writers \ {w} :
          /\ IvWInv(u)'
          /\ IvOwn(u)' <=> IvOwn(u)
          /\ IvLivePre(u)' <=> IvLivePre(u)
          /\ IvLivePost(u)' <=> IvLivePost(u)
          /\ IvNext(u)' = IvNext(u)
  <2> SUFFICES ASSUME NEW u \in Writers \ {w}
               PROVE /\ IvWInv(u)'
                     /\ IvOwn(u)' <=> IvOwn(u)
                     /\ IvLivePre(u)' <=> IvLivePre(u)
                     /\ IvLivePost(u)' <=> IvLivePost(u)
                     /\ IvNext(u)' = IvNext(u)
    OBVIOUS
  <2>1. IvWFactsC(u) BY IvWFacts
  <2>2. IvWLoc(u) BY <1>0a DEF IvBasicC, TypeOK, IvWLoc
  <2>3. ~(IvLivePostS(wState[u], wManifest[u], wEpoch[u], wManifestLoad[u], ReadLastManifest)
          /\ IvNextS(wState[u], wNextWalId[u]) = LastWalId + 1)
    BY <1>6 DEF IvLivePost, IvNext
  <2>4. \A i \in DOMAIN wal : i \in DOMAIN wal' /\ wal'[i] = wal[i] BY <1>2
  <2>5. IvWInvS(wState[u], wEpoch[u], wManifest[u], wManifestLoad[u], wNextWalId[u], wMachineData[u], wReplayId[u], ReadLastManifest, LastWalId + 1,
                boundary.manifestId, wal', snapshot,
                Append(auxWrittenEntries, [walId |-> LastWalId + 1, value |-> v]))
    BY <2>1, <2>3, <2>4, <1>0a, IvWOtherAppend DEF IvWFactsC, IvBasicC
  <2> QED BY <2>2, <2>5, <1>1, <1>2, <1>3 DEF IvWInv, IvOwn, IvLivePre, IvLivePost, IvNext, IvWLoc
<1>12. /\ IvWInv(w)'
       /\ IvOwn(w)' <=> IvOwn(w)
       /\ IvLivePre(w)' <=> IvLivePre(w)
       /\ IvLivePost(w)' <=> IvLivePost(w)
       /\ IvNext(w)' = n + 1
  <2>1. /\ wState'[w] = READY /\ wNextWalId'[w] = n + 1
        /\ wMachineData'[w] = Append(wMachineData[w], v)
        /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = wManifest[w]
        /\ wManifestLoad'[w] = wManifestLoad[w] /\ wReplayId'[w] = wReplayId[w]
    BY <1>0a DEF IvBasicC, TypeOK
  <2>2. IvHPh(Append(wMachineData[w], v), n + 1, Append(hist, HE))
    BY <1>5, <1>4, <1>1, <1>0b, IvHPAppBoth DEF IvWFactsC
  <2>a. /\ wEpoch[w] \in Nat /\ wManifest[w] \in ManifestType \cup {NIL}
        /\ wManifestLoad[w] \in IvLdType /\ wReplayId[w] \in Nat
    BY <1>0b DEF IvWFactsC
  <2>b. IvWInvS(READY, wEpoch[w], wManifest[w], wManifestLoad[w], n, wMachineData[w], wReplayId[w],
                ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, hist)
    BY <1>0b DEF IvWFactsC
  <2>3. IvWInvS(READY, wEpoch[w], wManifest[w], wManifestLoad[w], n + 1, Append(wMachineData[w], v), wReplayId[w],
                ReadLastManifest, n, boundary.manifestId, wal', snapshot, Append(hist, HE))
    BY <2>a, <2>b, <2>2, <1>1, <1>0a, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvBasicC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
  <2>4. IvOwn(w)' <=> IvOwn(w) BY <2>1, <1>3 DEF IvOwn
  <2>5. IvLivePre(w)' <=> IvLivePre(w) BY <2>1, <1>3 DEF IvLivePre
  <2>6. IvLivePost(w)' <=> IvLivePost(w) BY <2>1, <1>3 DEF IvLivePost
  <2>7. IvNext(w)' = n + 1 BY <2>1, IvDist1, IvDist2, IvDist3, IvDist4 DEF IvNext, IvNextS
  <2>8. IvWInv(w)' BY <2>1, <2>3, <1>2, <1>3 DEF IvWInv
  <2> QED BY <2>4, <2>5, <2>6, <2>7, <2>8
<1>13. IvPairInv'
  <2>1. \A u \in Writers : /\ IvOwn(u)' <=> IvOwn(u)
                           /\ IvLivePre(u)' <=> IvLivePre(u)
                           /\ IvLivePost(u)' <=> IvLivePost(u)
    BY <1>11, <1>12
  <2>2. IvP_Uniq' BY <2>1, <1>0a DEF IvBasicC, IvPairInv, IvP_Uniq
  <2>3. IvP_Ex' BY <2>1, <1>3, <1>0a DEF IvBasicC, IvPairInv, IvP_Ex
  <2>4. IvP_Pre'
    <3> SUFFICES ASSUME NEW u \in Writers, NEW o \in Writers,
                        IvLivePre(u)', ~IvOwn(u)', IvOwn(o)', wState'[o] \in IvPost
                 PROVE IvNext(u)' <= LastWalId'
      BY DEF IvP_Pre
    <3>1. u # w BY <2>1, IvDist1, IvDist2, IvDist3, IvDist4 DEF IvLivePre, IvLivePreS
    <3>2. wState[o] \in IvPost BY <1>0a DEF IvBasicC, TypeOK
    <3>3. IvNext(u) <= LastWalId BY <2>1, <3>2, <1>0a DEF IvBasicC, IvPairInv, IvP_Pre
    <3>4. IvWFactsC(u) BY IvWFacts
    <3>5. IvNext(u) \in Nat BY <3>4, TLP!SMTT("r30") DEF IvWFactsC, IvNext, IvNextS
    <3>6. IvNext(u)' = IvNext(u) BY <3>1, <1>11
    <3> QED BY <3>5, <3>6, <3>3, <1>2, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC
  <2>5. IvP_Post'
    <3> SUFFICES ASSUME NEW x \in Writers, NEW y \in Writers,
                        IvLivePost(x)', IvLivePost(y)',
                        IvNext(x)' = LastWalId' + 1, IvNext(y)' = LastWalId' + 1
                 PROVE x = y
      BY DEF IvP_Post
    <3>1. \A z \in Writers \ {w} : IvLivePost(z) => IvNext(z) <= LastWalId + 1
      <4> SUFFICES ASSUME NEW z \in Writers \ {w}, IvLivePost(z) PROVE IvNext(z) <= LastWalId + 1
        OBVIOUS
      <4>1. IvWFactsC(z) BY IvWFacts
      <4> QED BY <4>1, <1>0a, TLP!SMTT("r30")
              DEF IvWFactsC, IvWInvS, IvW_FrontS, IvLivePost, IvNext, IvBasicC
    <3>2. x = w
      <4> SUFFICES ASSUME x # w PROVE FALSE OBVIOUS
      <4> QED BY <3>1, <1>11, <2>1, <1>2, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC
    <3>3. y = w
      <4> SUFFICES ASSUME y # w PROVE FALSE OBVIOUS
      <4> QED BY <3>1, <1>11, <2>1, <1>2, <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC
    <3> QED BY <3>2, <3>3
  <2> QED BY <2>2, <2>3, <2>4, <2>5 DEF IvPairInv
<1>14. \A u \in Writers : IvWInv(u)' BY <1>11, <1>12
<1> QED BY <1>7, <1>8, <1>9, <1>10, <1>13, <1>14 DEF IvInv

\* ---------------- manifest-writing actions ----------------

LEMMA IvClaimNew ==
  ASSUME IvInv, NEW w \in Writers,
         wState[w] = CLAIM_EPOCH,
         wManifest[w].id + 1 \notin DOMAIN manifest,
         wManifest[w].id + 1 > LastManifestId,
         manifest' = IvAdd(manifest, wManifest[w].id + 1, IvClaimMan(wManifest[w])),
         wManifest' = [wManifest EXCEPT ![w] = IvClaimMan(wManifest[w])],
         wState' = [wState EXCEPT ![w] = CHECK_BOUNDARY],
         wal' = wal, snapshot' = snapshot, boundary' = boundary, IvGcVUnch, IvAuxUnch,
         wEpoch' = wEpoch, wManifestLoad' = wManifestLoad,
         wNextWalId' = wNextWalId, wMachineData' = wMachineData, wReplayId' = wReplayId
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0b. IvWFactsC(w) BY IvWFacts
<1>0. /\ gcType' = gcType /\ gcState' = gcState /\ gcLastWalId' = gcLastWalId
      /\ gcBoundary' = gcBoundary /\ gcManifest' = gcManifest
      /\ auxUsedValues' = auxUsedValues /\ auxWrittenEntries' = auxWrittenEntries
  BY DEF IvGcVUnch, IvAuxUnch
<1>l. LastWalId' = LastWalId BY IvLWUnch
<1> DEFINE nid == wManifest[w].id + 1
<1> DEFINE NM == IvClaimMan(wManifest[w])
<1>1. /\ wManifest[w] \in ManifestType
      /\ wManifest[w] = ReadLastManifest
      /\ wManifestLoad[w] = IvResetLoad
      /\ wNextWalId[w] <= LastWalId + 1
      /\ wManifest[w].replayAfterWalId <= wNextWalId[w]
      /\ wNextWalId[w] \in Nat /\ wEpoch[w] \in Nat
  <2>1. /\ wManifest[w] # NIL /\ wManifest[w] \in ManifestType
        /\ wManifest[w].id >= 1 /\ wManifest[w].id <= ReadLastManifest.id
        /\ (wManifest[w].id = ReadLastManifest.id => wManifest[w] = ReadLastManifest)
        /\ wManifestLoad[w] = IvResetLoad
        /\ wNextWalId[w] <= LastWalId + 1
        /\ wManifest[w].replayAfterWalId <= wNextWalId[w]
        /\ wNextWalId[w] \in Nat /\ wEpoch[w] \in Nat
    BY <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ClaimS, IvW_NxAS, IvW_ResetS, IvValidate
  <2>2. wManifest[w].id = ReadLastManifest.id
    BY <2>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, ManifestType
  <2> QED BY <2>1, <2>2
<1>2. /\ NM \in ManifestType
      /\ NM.id = ReadLastManifest.id + 1 /\ NM.id > ReadLastManifest.id
      /\ NM.writerEpoch = ReadLastManifest.writerEpoch + 1
      /\ NM.writerEpoch > ReadLastManifest.writerEpoch
      /\ NM.replayAfterWalId = ReadLastManifest.replayAfterWalId
      /\ nid = ReadLastManifest.id + 1 /\ nid \in Nat /\ nid >= 2
  BY <1>1, <1>0a, TLP!SMTT("r30") DEF IvClaimMan, ManifestType, IvBasicC
<1>3. /\ DOMAIN manifest' = DOMAIN manifest \cup {nid}
      /\ manifest'[nid] = NM
      /\ \A i \in DOMAIN manifest : manifest'[i] = manifest[i]
      /\ LastManifestId' = nid
      /\ ReadLastManifest' = NM
      /\ IvM_Dom'
  <2>1. /\ DOMAIN manifest' = DOMAIN manifest \cup {nid}
        /\ manifest'[nid] = NM
        /\ \A i \in DOMAIN manifest : manifest'[i] = manifest[i]
        /\ LastManifestId' = IF nid > LastManifestId THEN nid ELSE LastManifestId
        /\ ReadLastManifest' = IF nid > LastManifestId THEN NM ELSE ReadLastManifest
        /\ IvM_Dom'
    BY <1>2, <1>0a, IvLMAdd DEF IvBasicC, IvManInv
  <2> QED BY <2>1
<1>4. TypeOK'
  <2>1. \A id \in DOMAIN manifest' : id \in Nat /\ manifest'[id] \in ManifestType
    BY <1>2, <1>3, <1>0a DEF IvBasicC, TypeOK
  <2>2. wManifest' \in [Writers -> ManifestType \cup {NIL}]
    BY <1>2, <1>0a DEF IvBasicC, TypeOK
  <2>3. wState' \in [Writers -> IvWStates]
    BY <1>0a DEF IvBasicC, TypeOK, IvWStates
  <2> QED BY <2>1, <2>2, <2>3, <1>0, <1>0a DEF IvBasicC, TypeOK, IvWStates
<1>5. IvManInv'
  <2>1. IvM_Key'
    BY <1>2, <1>3, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvManInv, IvM_Key
  <2>2. IvM_Hole'
    BY <1>2, <1>3, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvManInv, IvM_Hole
  <2>3. IvM_Bnd' /\ IvM_Rep'
    BY <1>1, <1>2, <1>3, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvManInv, IvM_Bnd, IvM_Rep, ManifestType, BoundaryType,
                                         IvWalInv, IvL_Rep
  <2> QED BY <1>3, <2>1, <2>2, <2>3 DEF IvManInv
<1>6. IvWalInv'
  <2>1. ReadLastManifest'.replayAfterWalId = ReadLastManifest.replayAfterWalId BY <1>2, <1>3
  <2> QED BY <2>1, <1>l, <1>0, <1>0a
      DEF IvBasicC, IvWalInv, IvL_Max, IvL_Rep, IvL_NH, IvL_HRange, IvL_HInc, IvL_DH, IvL_WH, IvL_Snap
<1>7. \A g \in GarbageCollectors : IvGcInv(g)'
  <2> SUFFICES ASSUME NEW g \in GarbageCollectors PROVE IvGcInv(g)' OBVIOUS
  <2>1. IvGFactsC(g) BY IvGFacts
  <2>2. IvGcInvS(gcState[g], gcType[g], gcLastWalId[g], gcBoundary[g], gcManifest[g],
                 NM, boundary, LastWalId)
    BY <2>1, <1>2, <1>0a, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvGFactsC, IvBasicC, IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS, IvG_DelS, IvG_LwS, ManifestType, BoundaryType, IvGStates
  <2> QED BY <2>2, <1>0, <1>3, <1>l DEF IvGcInv
<1>8. \A u \in Writers \ {w} :
         /\ IvWInv(u)'
         /\ ~IvOwn(u)'
         /\ IvLivePost(u)' => IvLivePost(u)
         /\ IvNext(u)' = IvNext(u)
  <2> SUFFICES ASSUME NEW u \in Writers \ {w}
               PROVE /\ IvWInv(u)'
                     /\ ~IvOwn(u)'
                     /\ IvLivePost(u)' => IvLivePost(u)
                     /\ IvNext(u)' = IvNext(u)
    OBVIOUS
  <2>1. IvWFactsC(u) BY IvWFacts
  <2>2. IvWLoc(u) BY <1>0a DEF IvBasicC, TypeOK, IvWLoc
  <2>3. /\ IvWInvS(wState[u], wEpoch[u], wManifest[u], wManifestLoad[u], wNextWalId[u], wMachineData[u], wReplayId[u], NM, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ ~IvOwnS(wState[u], wManifest[u], wEpoch[u], NM)
        /\ IvLivePreS(wState[u], wManifest[u], wEpoch[u], wManifestLoad[u], NM, boundary.manifestId) =>
              IvLivePreS(wState[u], wManifest[u], wEpoch[u], wManifestLoad[u], ReadLastManifest, boundary.manifestId)
        /\ IvLivePostS(wState[u], wManifest[u], wEpoch[u], wManifestLoad[u], NM) =>
              IvLivePostS(wState[u], wManifest[u], wEpoch[u], wManifestLoad[u], ReadLastManifest)
    BY <2>1, <1>2, <1>0a, IvWOtherBump DEF IvWFactsC, IvBasicC
  <2>4. IvWInv(u)' BY <2>2, <2>3, <1>0, <1>3, <1>l DEF IvWInv, IvWLoc
  <2>5. ~IvOwn(u)' BY <2>2, <2>3, <1>3 DEF IvOwn, IvWLoc
  <2>6. IvLivePost(u)' => IvLivePost(u) BY <2>2, <2>3, <1>3 DEF IvLivePost, IvWLoc
  <2>7. IvNext(u)' = IvNext(u) BY <2>2 DEF IvNext, IvWLoc
  <2> QED BY <2>4, <2>5, <2>6, <2>7
<1>9. /\ IvWInv(w)'
      /\ IvOwn(w)'
      /\ ~IvLivePost(w)'
      /\ wState'[w] = CHECK_BOUNDARY
  <2>1. wState'[w] = CHECK_BOUNDARY /\ wManifest'[w] = NM BY <1>0a DEF IvBasicC, TypeOK
  <2>2. IvWInvS(CHECK_BOUNDARY, wEpoch[w], NM, wManifestLoad[w], wNextWalId[w], wMachineData[w], wReplayId[w],
                NM, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
    BY <1>1, <1>2, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
  <2>3. IvOwnS(CHECK_BOUNDARY, NM, wEpoch[w], NM) BY DEF IvOwnS
  <2>4. ~IvLivePostS(CHECK_BOUNDARY, NM, wEpoch[w], wManifestLoad[w], NM) BY IvDist1, IvDist2, IvDist3, IvDist4 DEF IvLivePostS
  <2>5. IvWInv(w)' BY <2>1, <2>2, <1>0, <1>3, <1>l DEF IvWInv
  <2>6. IvOwn(w)' BY <2>1, <2>3, <1>3 DEF IvOwn
  <2>7. ~IvLivePost(w)' BY <2>1, <2>4, <1>3 DEF IvLivePost
  <2> QED BY <2>1, <2>5, <2>6, <2>7
<1>10. IvPairInv'
  <2>1. \A u \in Writers : IvOwn(u)' <=> u = w BY <1>8, <1>9
  <2>2. IvP_Uniq' BY <2>1 DEF IvP_Uniq
  <2>3. IvP_Ex' BY <2>1 DEF IvP_Ex
  <2>4. IvP_Pre' BY <2>1, <1>9, IvDist1, IvDist2, IvDist3, IvDist4 DEF IvP_Pre, IvPost
  <2>5. IvP_Post'
    <3> SUFFICES ASSUME NEW x \in Writers, NEW y \in Writers,
                        IvLivePost(x)', IvLivePost(y)',
                        IvNext(x)' = LastWalId' + 1, IvNext(y)' = LastWalId' + 1
                 PROVE x = y
      BY DEF IvP_Post
    <3>1. x # w /\ y # w BY <1>9
    <3>2. /\ IvLivePost(x) /\ IvLivePost(y)
          /\ IvNext(x) = LastWalId + 1 /\ IvNext(y) = LastWalId + 1
      BY <3>1, <1>8, <1>l
    <3> QED BY <3>2, <1>0a DEF IvBasicC, IvPairInv, IvP_Post
  <2> QED BY <2>2, <2>3, <2>4, <2>5 DEF IvPairInv
<1>11. \A u \in Writers : IvWInv(u)' BY <1>8, <1>9
<1> QED BY <1>4, <1>5, <1>6, <1>7, <1>10, <1>11 DEF IvInv


LEMMA IvComOwner ==
  ASSUME IvInv, NEW w \in Writers,
         wState[w] = COMMIT_SNAPSHOT, IvOwn(w),
         manifest' = IvAdd(manifest, wManifest[w].id + 1, IvComMan(wManifest[w], wNextWalId[w])),
         wManifest' = [wManifest EXCEPT ![w] = IvComMan(wManifest[w], wNextWalId[w])],
         wState' = [wState EXCEPT ![w] = READY],
         wal' = wal, snapshot' = snapshot, boundary' = boundary, IvGcVUnch, IvAuxUnch,
         wEpoch' = wEpoch, wManifestLoad' = wManifestLoad,
         wNextWalId' = wNextWalId, wMachineData' = wMachineData, wReplayId' = wReplayId
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0b. IvWFactsC(w) BY IvWFacts
<1>0. /\ gcType' = gcType /\ gcState' = gcState /\ gcLastWalId' = gcLastWalId
      /\ gcBoundary' = gcBoundary /\ gcManifest' = gcManifest
      /\ auxUsedValues' = auxUsedValues /\ auxWrittenEntries' = auxWrittenEntries
  BY DEF IvGcVUnch, IvAuxUnch
<1>l. LastWalId' = LastWalId BY IvLWUnch
<1> DEFINE n == wNextWalId[w]
<1> DEFINE nid == wManifest[w].id + 1
<1> DEFINE CM == IvComMan(wManifest[w], wNextWalId[w])
<1>1. /\ wManifest[w] = ReadLastManifest
      /\ wManifest[w] \in ManifestType
      /\ wEpoch[w] = ReadLastManifest.writerEpoch
      /\ n = LastWalId + 1 /\ n \in Nat
      /\ n - 1 \in DOMAIN snapshot /\ snapshot[n - 1] = wMachineData[w]
      /\ IvHPh(wMachineData[w], n, auxWrittenEntries)
      /\ wManifestLoad[w] = IvResetLoad
  <2>1. wEpoch[w] = ReadLastManifest.writerEpoch
    BY IvDist1, IvDist2, IvDist3, IvDist4 DEF IvOwn, IvOwnS, IvActive
  <2>2. /\ wManifest[w] = ReadLastManifest
        /\ IvNextS(COMMIT_SNAPSHOT, n) = LastWalId + 1
        /\ n - 1 \in DOMAIN snapshot /\ snapshot[n - 1] = wMachineData[w]
        /\ IvHPh(wMachineData[w], n, auxWrittenEntries)
        /\ wManifestLoad[w] = IvResetLoad
        /\ n \in Nat
    BY <1>0b, IvDist1, IvDist2, IvDist3, IvDist4 DEF IvWFactsC, IvWInvS, IvOwn, IvO_ManS, IvO_FrontS, IvO_CommitS, IvW_HistS,
                     IvPost, IvW_ResetS, IvValidate
  <2>3. n = LastWalId + 1 BY <2>2, IvDist1, IvDist2, IvDist3, IvDist4 DEF IvNextS
  <2> QED BY <2>1, <2>2, <2>3, <1>0a DEF IvBasicC
<1>2. /\ CM \in ManifestType
      /\ CM.id = ReadLastManifest.id + 1 /\ CM.id > ReadLastManifest.id
      /\ CM.writerEpoch = ReadLastManifest.writerEpoch
      /\ CM.replayAfterWalId = n
      /\ ReadLastManifest.replayAfterWalId <= CM.replayAfterWalId
      /\ nid = ReadLastManifest.id + 1 /\ nid \in Nat /\ nid >= 2
      /\ nid > LastManifestId
  BY <1>1, <1>0a, TLP!SMTT("r30") DEF IvComMan, ManifestType, IvBasicC, IvWalInv, IvL_Rep
<1>3. /\ DOMAIN manifest' = DOMAIN manifest \cup {nid}
      /\ manifest'[nid] = CM
      /\ \A i \in DOMAIN manifest : manifest'[i] = manifest[i]
      /\ LastManifestId' = nid
      /\ ReadLastManifest' = CM
      /\ IvM_Dom'
  <2>0. nid \notin DOMAIN manifest BY <1>2, <1>0a, TLP!SMTT("r30") DEF IvBasicC
  <2>1. /\ DOMAIN manifest' = DOMAIN manifest \cup {nid}
        /\ manifest'[nid] = CM
        /\ \A i \in DOMAIN manifest : manifest'[i] = manifest[i]
        /\ LastManifestId' = IF nid > LastManifestId THEN nid ELSE LastManifestId
        /\ ReadLastManifest' = IF nid > LastManifestId THEN CM ELSE ReadLastManifest
        /\ IvM_Dom'
    BY <2>0, <1>2, <1>0a, IvLMAdd DEF IvBasicC, IvManInv
  <2> QED BY <2>1, <1>2
<1>4. TypeOK'
  <2>1. \A id \in DOMAIN manifest' : id \in Nat /\ manifest'[id] \in ManifestType
    BY <1>2, <1>3, <1>0a DEF IvBasicC, TypeOK
  <2>2. wManifest' \in [Writers -> ManifestType \cup {NIL}]
    BY <1>2, <1>0a DEF IvBasicC, TypeOK
  <2>3. wState' \in [Writers -> IvWStates]
    BY <1>0a DEF IvBasicC, TypeOK, IvWStates
  <2> QED BY <2>1, <2>2, <2>3, <1>0, <1>0a DEF IvBasicC, TypeOK, IvWStates
<1>5. IvManInv'
  <2>1. IvM_Key'
    BY <1>2, <1>3, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvManInv, IvM_Key
  <2>2. IvM_Hole'
    BY <1>2, <1>3, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvManInv, IvM_Hole
  <2>3. IvM_Bnd' /\ IvM_Rep'
    BY <1>1, <1>2, <1>3, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvManInv, IvM_Bnd, IvM_Rep, ManifestType, BoundaryType,
                                         IvWalInv, IvL_Rep
  <2> QED BY <1>3, <2>1, <2>2, <2>3 DEF IvManInv
<1>6. IvWalInv'
  <2>1. ReadLastManifest'.replayAfterWalId = LastWalId + 1 BY <1>1, <1>2, <1>3
  <2>2. IvL_Max' /\ IvL_HRange' /\ IvL_HInc' /\ IvL_DH'
    BY <1>0, <1>l, <1>0a DEF IvBasicC, IvWalInv, IvL_Max, IvL_HRange, IvL_HInc, IvL_DH
  <2>3. IvL_Rep' /\ IvL_NH' BY <2>1, <1>l, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvL_Rep, IvL_NH
  <2>4. IvL_WH'
    <3>1. \A i \in 1..Len(auxWrittenEntries) : auxWrittenEntries[i].walId \in Nat
      BY <1>0a, IvHTyp DEF IvBasicC, TypeOK
    <3> QED BY <3>1, <2>1, <1>0, <1>l, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvWalInv, IvL_HRange, IvL_WH
  <2>5. IvL_Snap'
    <3>1. ReadLastManifest'.replayAfterWalId = n BY <2>1, <1>1
    <3> QED BY <3>1, <1>1, <1>0 DEF IvL_Snap
  <2> QED BY <2>2, <2>3, <2>4, <2>5 DEF IvWalInv
<1>7. \A g \in GarbageCollectors : IvGcInv(g)'
  <2> SUFFICES ASSUME NEW g \in GarbageCollectors PROVE IvGcInv(g)' OBVIOUS
  <2>1. IvGFactsC(g) BY IvGFacts
  <2>2. IvGcInvS(gcState[g], gcType[g], gcLastWalId[g], gcBoundary[g], gcManifest[g],
                 CM, boundary, LastWalId)
    BY <2>1, <1>2, <1>0a, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvGFactsC, IvBasicC, IvGcInvS, IvG_TyS, IvG_ManS, IvG_BndS, IvG_AdvS, IvG_DelS, IvG_LwS, ManifestType, BoundaryType, IvGStates
  <2> QED BY <2>2, <1>0, <1>3, <1>l DEF IvGcInv
<1>8. \A u \in Writers \ {w} :
         /\ IvWInv(u)'
         /\ ~IvOwn(u)' /\ ~IvOwn(u)
         /\ IvLivePre(u)' => IvLivePre(u)
         /\ IvLivePost(u)' => IvLivePost(u)
         /\ IvNext(u)' = IvNext(u)
  <2> SUFFICES ASSUME NEW u \in Writers \ {w}
               PROVE /\ IvWInv(u)'
                     /\ ~IvOwn(u)' /\ ~IvOwn(u)
                     /\ IvLivePre(u)' => IvLivePre(u)
                     /\ IvLivePost(u)' => IvLivePost(u)
                     /\ IvNext(u)' = IvNext(u)
    OBVIOUS
  <2>0. ~IvOwn(u) BY <1>0a DEF IvBasicC, IvPairInv, IvP_Uniq
  <2>1. IvWFactsC(u) BY IvWFacts
  <2>2. IvWLoc(u) BY <1>0a DEF IvBasicC, TypeOK, IvWLoc
  <2>3. /\ IvWInvS(wState[u], wEpoch[u], wManifest[u], wManifestLoad[u], wNextWalId[u], wMachineData[u], wReplayId[u], CM, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ ~IvOwnS(wState[u], wManifest[u], wEpoch[u], CM)
        /\ IvLivePreS(wState[u], wManifest[u], wEpoch[u], wManifestLoad[u], CM, boundary.manifestId) =>
              IvLivePreS(wState[u], wManifest[u], wEpoch[u], wManifestLoad[u], ReadLastManifest, boundary.manifestId)
        /\ IvLivePostS(wState[u], wManifest[u], wEpoch[u], wManifestLoad[u], CM) =>
              IvLivePostS(wState[u], wManifest[u], wEpoch[u], wManifestLoad[u], ReadLastManifest)
    <3>1. ~IvOwnS(wState[u], wManifest[u], wEpoch[u], ReadLastManifest) BY <2>0 DEF IvOwn
    <3> QED BY <3>1, <2>1, <1>2, <1>0a, IvWOtherCommit DEF IvWFactsC, IvBasicC
  <2>4. IvWInv(u)' BY <2>2, <2>3, <1>0, <1>3, <1>l DEF IvWInv, IvWLoc
  <2>5. ~IvOwn(u)' BY <2>2, <2>3, <1>3 DEF IvOwn, IvWLoc
  <2>6. IvLivePre(u)' => IvLivePre(u) BY <2>2, <2>3, <1>3 DEF IvLivePre, IvWLoc
  <2>7. IvLivePost(u)' => IvLivePost(u) BY <2>2, <2>3, <1>3 DEF IvLivePost, IvWLoc
  <2>8. IvNext(u)' = IvNext(u) BY <2>2 DEF IvNext, IvWLoc
  <2> QED BY <2>0, <2>4, <2>5, <2>6, <2>7, <2>8
<1>9. /\ IvWInv(w)'
      /\ IvOwn(w)'
      /\ ~IvLivePre(w)'
      /\ IvLivePost(w)' /\ IvNext(w)' = LastWalId + 1
      /\ IvLivePost(w) /\ IvNext(w) = LastWalId + 1
  <2>1. wState'[w] = READY /\ wManifest'[w] = CM BY <1>0a DEF IvBasicC, TypeOK
  <2>2. IvWInvS(READY, wEpoch[w], CM, wManifestLoad[w], wNextWalId[w], wMachineData[w], wReplayId[w],
                CM, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
    BY <1>1, <1>2, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
  <2>3. IvOwnS(READY, CM, wEpoch[w], CM) BY <1>1, <1>2, IvDist1, IvDist2, IvDist3, IvDist4 DEF IvOwnS, IvActive
  <2>4. ~IvLivePreS(READY, CM, wEpoch[w], wManifestLoad[w], CM, boundary.manifestId) BY IvDist1, IvDist2, IvDist3, IvDist4 DEF IvLivePreS
  <2>5. IvLivePostS(READY, CM, wEpoch[w], wManifestLoad[w], CM) BY IvDist1, IvDist2, IvDist3, IvDist4 DEF IvLivePostS
  <2>6. IvNextS(READY, n) = n BY IvDist1, IvDist2, IvDist3, IvDist4 DEF IvNextS
  <2>7. IvWInv(w)' BY <2>1, <2>2, <1>0, <1>3, <1>l DEF IvWInv
  <2>8. IvOwn(w)' BY <2>1, <2>3, <1>3 DEF IvOwn
  <2>9. ~IvLivePre(w)' BY <2>1, <2>4, <1>3 DEF IvLivePre
  <2>10. IvLivePost(w)' /\ IvNext(w)' = LastWalId + 1 BY <2>1, <2>5, <2>6, <1>1, <1>3, <1>l DEF IvLivePost, IvNext
  <2>11. IvLivePost(w) /\ IvNext(w) = LastWalId + 1 BY <1>1, IvDist1, IvDist2, IvDist3, IvDist4 DEF IvLivePost, IvLivePostS, IvNext, IvNextS
  <2> QED BY <2>7, <2>8, <2>9, <2>10, <2>11
<1>10. IvPairInv'
  <2>1. \A u \in Writers : IvOwn(u)' <=> u = w BY <1>8, <1>9
  <2>2. IvP_Uniq' BY <2>1 DEF IvP_Uniq
  <2>3. IvP_Ex' BY <2>1 DEF IvP_Ex
  <2>4. IvP_Pre'
    <3> SUFFICES ASSUME NEW u \in Writers, NEW o \in Writers,
                        IvLivePre(u)', ~IvOwn(u)', IvOwn(o)', wState'[o] \in IvPost
                 PROVE IvNext(u)' <= LastWalId'
      BY DEF IvP_Pre
    <3>1. o = w /\ u # w BY <2>1
    <3>2. IvLivePre(u) /\ ~IvOwn(u) /\ IvNext(u)' = IvNext(u) BY <3>1, <1>8
    <3>3. IvOwn(w) /\ wState[w] \in IvPost BY DEF IvPost
    <3>4. IvNext(u) <= LastWalId BY <3>2, <3>3, <1>0a DEF IvBasicC, IvPairInv, IvP_Pre
    <3> QED BY <3>2, <3>4, <1>l
  <2>5. IvP_Post'
    <3> SUFFICES ASSUME NEW x \in Writers, NEW y \in Writers,
                        IvLivePost(x)', IvLivePost(y)',
                        IvNext(x)' = LastWalId' + 1, IvNext(y)' = LastWalId' + 1
                 PROVE x = y
      BY DEF IvP_Post
    <3>1. x = w
      <4> SUFFICES ASSUME x # w PROVE FALSE OBVIOUS
      <4>1. IvLivePost(x) /\ IvNext(x) = LastWalId + 1 BY <1>8, <1>l
      <4> QED BY <4>1, <1>9, <1>0a DEF IvBasicC, IvPairInv, IvP_Post
    <3>2. y = w
      <4> SUFFICES ASSUME y # w PROVE FALSE OBVIOUS
      <4>1. IvLivePost(y) /\ IvNext(y) = LastWalId + 1 BY <1>8, <1>l
      <4> QED BY <4>1, <1>9, <1>0a DEF IvBasicC, IvPairInv, IvP_Post
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>2, <2>3, <2>4, <2>5 DEF IvPairInv
<1>11. \A u \in Writers : IvWInv(u)' BY <1>8, <1>9
<1> QED BY <1>4, <1>5, <1>6, <1>7, <1>10, <1>11 DEF IvInv


LEMMA IvActClaim ==
  ASSUME IvInv, NEW w \in Writers, ClaimEpoch(w)
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0b. IvWFactsC(w) BY IvWFacts
<1>d. /\ wState[w] = CLAIM_EPOCH
      /\ \/ /\ wManifest[w].id + 1 \in DOMAIN manifest
            /\ wState' = [wState EXCEPT ![w] = IDLE]
            /\ manifest' = manifest
            /\ wManifest' = wManifest
         \/ /\ wManifest[w].id + 1 \notin DOMAIN manifest
            /\ manifest' = IvAdd(manifest, wManifest[w].id + 1, IvClaimMan(wManifest[w]))
            /\ wManifest' = [wManifest EXCEPT ![w] = IvClaimMan(wManifest[w])]
            /\ wState' = [wState EXCEPT ![w] = CHECK_BOUNDARY]
      /\ UNCHANGED <<gcVars, auxVars, wal, snapshot, boundary, wNextWalId,
                     wEpoch, wManifestLoad, wMachineData, wReplayId>>
  BY IvClaimDec
<1>u. /\ gcType' = gcType /\ gcState' = gcState /\ gcLastWalId' = gcLastWalId
      /\ gcBoundary' = gcBoundary /\ gcManifest' = gcManifest
      /\ auxUsedValues' = auxUsedValues /\ auxWrittenEntries' = auxWrittenEntries
      /\ wal' = wal /\ snapshot' = snapshot /\ boundary' = boundary
      /\ wNextWalId' = wNextWalId /\ wEpoch' = wEpoch /\ wManifestLoad' = wManifestLoad
      /\ wMachineData' = wMachineData /\ wReplayId' = wReplayId
  BY <1>d DEF gcVars, auxVars
<1>a. /\ wManifest[w] # NIL /\ wManifest[w] \in ManifestType
      /\ wManifest[w].id >= 1 /\ wManifest[w].id <= ReadLastManifest.id
      /\ (wManifest[w].id = ReadLastManifest.id => wManifest[w] = ReadLastManifest)
      /\ wManifest[w].replayAfterWalId >= 1
      /\ wManifest[w].replayAfterWalId <= LastWalId + 1
  BY <1>d, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30") DEF IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS
<1>1. CASE wManifest[w].id + 1 \in DOMAIN manifest
  <2>1. /\ wState[w] = CLAIM_EPOCH
        /\ IvGUnch
        /\ wState' = [wState EXCEPT ![w] = IDLE]
        /\ wManifest' = wManifest
        /\ wEpoch' = wEpoch /\ wManifestLoad' = wManifestLoad /\ wNextWalId' = wNextWalId
        /\ wMachineData' = wMachineData /\ wReplayId' = wReplayId
    BY <1>1, <1>d, <1>u DEF IvGUnch
  <2>n. /\ wState'[w] = IDLE /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = wManifest[w]
        /\ wManifestLoad'[w] = wManifestLoad[w] /\ wNextWalId'[w] = wNextWalId[w]
        /\ wMachineData'[w] = wMachineData[w] /\ wReplayId'[w] = wReplayId[w]
    BY <2>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
  <2>c. /\ IvWInvS(IDLE, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], wMachineData[w], wReplayId[w],
                ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                      IDLE, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], ReadLastManifest, LastWalId, boundary.manifestId)
    BY <2>1, <1>a, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
  <2>t. TypeOK'
    BY <2>1, <2>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, TypeOK, IvGUnch, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
  <2>u. \A u \in Writers \ {w} : IvWLoc(u)
    BY <2>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
  <2>p. IvWInvP(w) /\ IvLocCondP(w)
    BY <2>n, <2>c, <2>1 DEF IvWInvP, IvLocCondP
  <2> QED BY <2>t, <2>u, <2>p, <2>1, IvLocalStep
<1>2. CASE wManifest[w].id + 1 \notin DOMAIN manifest /\ wManifest[w].id + 1 > LastManifestId
  <2>1. /\ manifest' = IvAdd(manifest, wManifest[w].id + 1, IvClaimMan(wManifest[w]))
        /\ wManifest' = [wManifest EXCEPT ![w] = IvClaimMan(wManifest[w])]
        /\ wState' = [wState EXCEPT ![w] = CHECK_BOUNDARY]
    BY <1>2, <1>d
  <2>2. IvGcVUnch /\ IvAuxUnch BY <1>u DEF IvGcVUnch, IvAuxUnch
  <2> QED BY <2>1, <2>2, <1>2, <1>d, <1>u, IvClaimNew
<1>3. CASE wManifest[w].id + 1 \notin DOMAIN manifest /\ ~(wManifest[w].id + 1 > LastManifestId)
  <2> DEFINE nid == wManifest[w].id + 1
  <2> DEFINE NM == IvClaimMan(wManifest[w])
  <2>0. /\ manifest' = IvAdd(manifest, nid, NM)
        /\ wManifest' = [wManifest EXCEPT ![w] = NM]
        /\ wState' = [wState EXCEPT ![w] = CHECK_BOUNDARY]
        /\ wState[w] = CLAIM_EPOCH
        /\ wEpoch' = wEpoch /\ wManifestLoad' = wManifestLoad /\ wNextWalId' = wNextWalId
        /\ wMachineData' = wMachineData /\ wReplayId' = wReplayId
    BY <1>3, <1>d, <1>u
  <2>1. /\ NM \in ManifestType
        /\ NM.id = nid /\ NM.writerEpoch = wManifest[w].writerEpoch + 1
        /\ NM.replayAfterWalId = wManifest[w].replayAfterWalId
    BY <1>a, TLP!SMTT("r30") DEF IvClaimMan, ManifestType
  <2>2. /\ nid \in Nat /\ nid >= 2 /\ nid < LastManifestId /\ nid <= boundary.manifestId
        /\ LastManifestId >= 2 /\ ReadLastManifest.id = LastManifestId
        /\ nid < ReadLastManifest.id
    BY <1>3, <1>a, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvManInv, IvM_Hole, ManifestType
  <2>3. /\ DOMAIN manifest' = DOMAIN manifest \cup {nid}
        /\ manifest'[nid] = NM
        /\ \A i \in DOMAIN manifest : manifest'[i] = manifest[i]
        /\ LastManifestId' = LastManifestId
        /\ ReadLastManifest' = ReadLastManifest
        /\ IvM_Dom'
    <3>1. /\ DOMAIN manifest' = DOMAIN manifest \cup {nid}
          /\ manifest'[nid] = NM
          /\ \A i \in DOMAIN manifest : manifest'[i] = manifest[i]
          /\ LastManifestId' = IF nid > LastManifestId THEN nid ELSE LastManifestId
          /\ ReadLastManifest' = IF nid > LastManifestId THEN NM ELSE ReadLastManifest
          /\ IvM_Dom'
      BY <2>0, <2>2, <1>3, <1>0a, IvLMAdd DEF IvBasicC, IvManInv
    <3>2. ~(nid > LastManifestId) BY <2>2, <1>0a, TLP!SMTT("r30") DEF IvBasicC
    <3> QED BY <3>1, <3>2
  <2>4. IvManInv'
    <3>1. IvM_Key' BY <2>1, <2>2, <2>3, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvManInv, IvM_Key
    <3>2. IvM_Hole' BY <2>3, <1>u, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvManInv, IvM_Hole
    <3>3. IvM_Bnd' /\ IvM_Rep' BY <2>3, <1>u, <1>0a DEF IvBasicC, IvManInv, IvM_Bnd, IvM_Rep
    <3> QED BY <2>3, <3>1, <3>2, <3>3 DEF IvManInv
  <2>5. IvGUnchM BY <1>u DEF IvGUnchM
  <2>n. /\ wState'[w] = CHECK_BOUNDARY /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = IvClaimMan(wManifest[w])
        /\ wManifestLoad'[w] = wManifestLoad[w] /\ wNextWalId'[w] = wNextWalId[w]
        /\ wMachineData'[w] = wMachineData[w] /\ wReplayId'[w] = wReplayId[w]
    BY <2>0, <1>u, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
  <2>c. /\ IvWInvS(CHECK_BOUNDARY, wEpoch[w], IvClaimMan(wManifest[w]), wManifestLoad[w], wNextWalId[w], wMachineData[w], wReplayId[w],
                ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                      CHECK_BOUNDARY, wEpoch[w], IvClaimMan(wManifest[w]), wManifestLoad[w], wNextWalId[w], ReadLastManifest, LastWalId, boundary.manifestId)
    BY <2>0, <2>1, <2>2, <1>a, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType, BoundaryType
  <2>t. TypeOK'
    BY <2>1, <2>2, <2>3, <2>0, <1>u, <2>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, TypeOK, IvGUnchM, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
  <2>u. \A u \in Writers \ {w} : IvWLoc(u)
    BY <2>0, <1>u, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
  <2>p. IvWInvP(w) /\ IvLocCondP(w)
    BY <2>n, <2>c, <2>0, <2>5, <2>3, <2>4 DEF IvWInvP, IvLocCondP
  <2> QED BY <2>t, <2>u, <2>p, <2>0, <2>5, <2>3, <2>4, IvLocalStepM
<1> QED BY <1>1, <1>2, <1>3


LEMMA IvActCom ==
  ASSUME IvInv, NEW w \in Writers, CommitSnapshot(w)
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0b. IvWFactsC(w) BY IvWFacts
<1>d. /\ wState[w] = COMMIT_SNAPSHOT
      /\ \/ /\ wManifest[w].id + 1 \in DOMAIN manifest
            /\ wState' = [wState EXCEPT ![w] = FENCED]
            /\ manifest' = manifest
            /\ wManifest' = wManifest
         \/ /\ wManifest[w].id + 1 \notin DOMAIN manifest
            /\ manifest' = IvAdd(manifest, wManifest[w].id + 1,
                                 IvComMan(wManifest[w], wNextWalId[w]))
            /\ wManifest' = [wManifest EXCEPT ![w] = IvComMan(wManifest[w], wNextWalId[w])]
            /\ wState' = [wState EXCEPT ![w] = READY]
      /\ UNCHANGED <<gcVars, auxVars, wal, snapshot, boundary, wManifestLoad,
                     wEpoch, wNextWalId, wMachineData, wReplayId>>
  BY IvComDec
<1>u. /\ gcType' = gcType /\ gcState' = gcState /\ gcLastWalId' = gcLastWalId
      /\ gcBoundary' = gcBoundary /\ gcManifest' = gcManifest
      /\ auxUsedValues' = auxUsedValues /\ auxWrittenEntries' = auxWrittenEntries
      /\ wal' = wal /\ snapshot' = snapshot /\ boundary' = boundary
      /\ wNextWalId' = wNextWalId /\ wEpoch' = wEpoch /\ wManifestLoad' = wManifestLoad
      /\ wMachineData' = wMachineData /\ wReplayId' = wReplayId
  BY <1>d DEF gcVars, auxVars
<1>a. /\ wManifest[w] # NIL /\ wManifest[w] \in ManifestType
      /\ wManifest[w].id >= 1 /\ wManifest[w].id <= ReadLastManifest.id
      /\ (wManifest[w].id = ReadLastManifest.id => wManifest[w] = ReadLastManifest)
      /\ wManifest[w].writerEpoch = wEpoch[w]
      /\ wEpoch[w] <= ReadLastManifest.writerEpoch
      /\ wNextWalId[w] \in Nat /\ wNextWalId[w] >= 1 /\ wEpoch[w] \in Nat
  BY <1>d, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
  DEF IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_EpEqS, IvW_EpS, IvW_NPosS, IvActive, IvValidate
<1>b. wNextWalId[w] <= LastWalId + 1
  <2>1. \/ wNextWalId[w] = LastWalId + 1
        \/ wNextWalId[w] \in DOMAIN wal
    BY <1>d, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4 DEF IvWFactsC, IvWInvS, IvW_FrontS, IvLivePostS, IvNextS
  <2> QED BY <2>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvWalInv, IvL_Max
<1>1. CASE wManifest[w].id + 1 \in DOMAIN manifest
  <2>0. ~IvOwnS(wState[w], wManifest[w], wEpoch[w], ReadLastManifest)
    <3> SUFFICES ASSUME IvOwnS(wState[w], wManifest[w], wEpoch[w], ReadLastManifest) PROVE FALSE
      OBVIOUS
    <3>1. wManifest[w] = ReadLastManifest BY <1>0b DEF IvWFactsC, IvWInvS, IvO_ManS
    <3> QED BY <3>1, <1>1, <1>a, <1>0a, TLP!SMTT("r30") DEF IvBasicC, ManifestType
  <2>0b. wEpoch[w] < ReadLastManifest.writerEpoch
    BY <2>0, <1>a, <1>d, <1>0a, IvDist1, IvDist2, IvDist3, IvDist4, TLP!SMTT("r30") DEF IvOwnS, IvActive, IvBasicC, ManifestType
  <2>1. /\ wState[w] = COMMIT_SNAPSHOT
        /\ IvGUnch
        /\ wState' = [wState EXCEPT ![w] = FENCED]
        /\ wManifest' = wManifest
        /\ wEpoch' = wEpoch /\ wManifestLoad' = wManifestLoad /\ wNextWalId' = wNextWalId
        /\ wMachineData' = wMachineData /\ wReplayId' = wReplayId
    BY <1>1, <1>d, <1>u DEF IvGUnch
  <2>n. /\ wState'[w] = FENCED /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = wManifest[w]
        /\ wManifestLoad'[w] = wManifestLoad[w] /\ wNextWalId'[w] = wNextWalId[w]
        /\ wMachineData'[w] = wMachineData[w] /\ wReplayId'[w] = wReplayId[w]
    BY <2>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
  <2>c. /\ IvWInvS(FENCED, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], wMachineData[w], wReplayId[w],
                ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                      FENCED, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], ReadLastManifest, LastWalId, boundary.manifestId)
    BY <2>0, <2>0b, <2>1, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
  <2>t. TypeOK'
    BY <2>1, <2>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, TypeOK, IvGUnch, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
  <2>u. \A u \in Writers \ {w} : IvWLoc(u)
    BY <2>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
  <2>p. IvWInvP(w) /\ IvLocCondP(w)
    BY <2>n, <2>c, <2>1 DEF IvWInvP, IvLocCondP
  <2> QED BY <2>t, <2>u, <2>p, <2>1, IvLocalStep
<1>2. CASE wManifest[w].id + 1 \notin DOMAIN manifest /\ IvOwn(w)
  <2>1. /\ manifest' = IvAdd(manifest, wManifest[w].id + 1, IvComMan(wManifest[w], wNextWalId[w]))
        /\ wManifest' = [wManifest EXCEPT ![w] = IvComMan(wManifest[w], wNextWalId[w])]
        /\ wState' = [wState EXCEPT ![w] = READY]
    BY <1>2, <1>d
  <2>2. IvGcVUnch /\ IvAuxUnch BY <1>u DEF IvGcVUnch, IvAuxUnch
  <2> QED BY <2>1, <2>2, <1>2, <1>d, <1>u, IvComOwner
<1>3. CASE wManifest[w].id + 1 \notin DOMAIN manifest /\ ~IvOwn(w)
  <2> DEFINE nid == wManifest[w].id + 1
  <2> DEFINE CM == IvComMan(wManifest[w], wNextWalId[w])
  <2>0. /\ manifest' = IvAdd(manifest, nid, CM)
        /\ wManifest' = [wManifest EXCEPT ![w] = CM]
        /\ wState' = [wState EXCEPT ![w] = READY]
        /\ wState[w] = COMMIT_SNAPSHOT
        /\ wEpoch' = wEpoch /\ wManifestLoad' = wManifestLoad /\ wNextWalId' = wNextWalId
        /\ wMachineData' = wMachineData /\ wReplayId' = wReplayId
    BY <1>3, <1>d, <1>u
  <2>e1. ~IvOwnS(wState[w], wManifest[w], wEpoch[w], ReadLastManifest) BY <1>3 DEF IvOwn
  <2>e2. wEpoch[w] < ReadLastManifest.writerEpoch
    BY <2>e1, <1>a, <1>d, <1>0a, IvDist1, IvDist2, IvDist3, IvDist4, TLP!SMTT("r30") DEF IvOwnS, IvActive, IvBasicC, ManifestType
  <2>e3. wManifest[w].id < ReadLastManifest.id
    BY <2>e2, <1>a, <1>0a, TLP!SMTT("r30") DEF IvBasicC, ManifestType
  <2>1. /\ CM \in ManifestType
        /\ CM.id = nid /\ CM.writerEpoch = wEpoch[w]
        /\ CM.replayAfterWalId = wNextWalId[w]
    BY <1>a, TLP!SMTT("r30") DEF IvComMan, ManifestType
  <2>2. /\ nid \in Nat /\ nid >= 2 /\ nid < LastManifestId /\ nid <= boundary.manifestId
        /\ LastManifestId >= 2 /\ ReadLastManifest.id = LastManifestId
        /\ nid < ReadLastManifest.id
    BY <2>e3, <1>3, <1>a, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvManInv, IvM_Hole, ManifestType
  <2>3. /\ DOMAIN manifest' = DOMAIN manifest \cup {nid}
        /\ manifest'[nid] = CM
        /\ \A i \in DOMAIN manifest : manifest'[i] = manifest[i]
        /\ LastManifestId' = LastManifestId
        /\ ReadLastManifest' = ReadLastManifest
        /\ IvM_Dom'
    <3>1. /\ DOMAIN manifest' = DOMAIN manifest \cup {nid}
          /\ manifest'[nid] = CM
          /\ \A i \in DOMAIN manifest : manifest'[i] = manifest[i]
          /\ LastManifestId' = IF nid > LastManifestId THEN nid ELSE LastManifestId
          /\ ReadLastManifest' = IF nid > LastManifestId THEN CM ELSE ReadLastManifest
          /\ IvM_Dom'
      BY <2>0, <2>2, <1>3, <1>0a, IvLMAdd DEF IvBasicC, IvManInv
    <3>2. ~(nid > LastManifestId) BY <2>2, <1>0a, TLP!SMTT("r30") DEF IvBasicC
    <3> QED BY <3>1, <3>2
  <2>4. IvManInv'
    <3>1. IvM_Key' BY <2>1, <2>2, <2>3, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvManInv, IvM_Key
    <3>2. IvM_Hole' BY <2>3, <1>u, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvManInv, IvM_Hole
    <3>3. IvM_Bnd' /\ IvM_Rep' BY <2>3, <1>u, <1>0a DEF IvBasicC, IvManInv, IvM_Bnd, IvM_Rep
    <3> QED BY <2>3, <3>1, <3>2, <3>3 DEF IvManInv
  <2>5. IvGUnchM BY <1>u DEF IvGUnchM
  <2>n. /\ wState'[w] = READY /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = (IvComMan(wManifest[w], wNextWalId[w]))
        /\ wManifestLoad'[w] = wManifestLoad[w] /\ wNextWalId'[w] = wNextWalId[w]
        /\ wMachineData'[w] = wMachineData[w] /\ wReplayId'[w] = wReplayId[w]
    BY <2>0, <1>u, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
  <2>c. /\ IvWInvS(READY, wEpoch[w], (IvComMan(wManifest[w], wNextWalId[w])), wManifestLoad[w], wNextWalId[w], wMachineData[w], wReplayId[w],
                ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                      READY, wEpoch[w], (IvComMan(wManifest[w], wNextWalId[w])), wManifestLoad[w], wNextWalId[w], ReadLastManifest, LastWalId, boundary.manifestId)
    BY <2>0, <2>e1, <2>e2, <2>e3, <2>1, <2>2, <1>a, <1>b, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
  <2>t. TypeOK'
    BY <2>1, <2>2, <2>3, <2>0, <1>u, <2>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, TypeOK, IvGUnchM, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
  <2>u. \A u \in Writers \ {w} : IvWLoc(u)
    BY <2>0, <1>u, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
  <2>p. IvWInvP(w) /\ IvLocCondP(w)
    BY <2>n, <2>c, <2>0, <2>5, <2>3, <2>4 DEF IvWInvP, IvLocCondP
  <2> QED BY <2>t, <2>u, <2>p, <2>0, <2>5, <2>3, <2>4, IvLocalStepM
<1> QED BY <1>1, <1>2, <1>3


LEMMA IvActWF ==
  ASSUME IvInv, NEW w \in Writers, WriteFenceWalEntry(w)
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0b. IvWFactsC(w) BY IvWFacts
<1>d. /\ wState[w] = WRITE_FENCE
      /\ \/ /\ wNextWalId[w] \in DOMAIN wal
            /\ wState' = [wState EXCEPT ![w] = VALIDATE_BEFORE_RETRY]
            /\ wal' = wal
         \/ /\ wNextWalId[w] \notin DOMAIN wal
            /\ wal' = IvAdd(wal, wNextWalId[w], [kind |-> FENCE, epoch |-> wEpoch[w]])
            /\ wState' = [wState EXCEPT ![w] = VALIDATE_BEFORE_REPLAY]
      /\ UNCHANGED <<gcVars, auxVars, manifest, snapshot, boundary, wEpoch, wManifest,
                     wManifestLoad, wNextWalId, wMachineData, wReplayId>>
  BY IvWFDec
<1>u. /\ gcType' = gcType /\ gcState' = gcState /\ gcLastWalId' = gcLastWalId
      /\ gcBoundary' = gcBoundary /\ gcManifest' = gcManifest
      /\ auxUsedValues' = auxUsedValues /\ auxWrittenEntries' = auxWrittenEntries
      /\ manifest' = manifest /\ snapshot' = snapshot /\ boundary' = boundary
      /\ wEpoch' = wEpoch /\ wManifest' = wManifest /\ wManifestLoad' = wManifestLoad
      /\ wNextWalId' = wNextWalId /\ wMachineData' = wMachineData /\ wReplayId' = wReplayId
  BY <1>d DEF gcVars, auxVars
<1>1. CASE wNextWalId[w] \in DOMAIN wal
  <2>0. wNextWalId[w] <= LastWalId BY <1>1, <1>0a DEF IvBasicC, IvWalInv, IvL_Max
  <2>1. /\ wState[w] = WRITE_FENCE
        /\ IvGUnch
        /\ wState' = [wState EXCEPT ![w] = VALIDATE_BEFORE_RETRY]
        /\ wEpoch' = wEpoch /\ wManifest' = wManifest /\ wManifestLoad' = wManifestLoad
        /\ wNextWalId' = wNextWalId /\ wMachineData' = wMachineData /\ wReplayId' = wReplayId
    BY <1>1, <1>d, <1>u DEF IvGUnch
  <2>n. /\ wState'[w] = VALIDATE_BEFORE_RETRY /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = wManifest[w]
        /\ wManifestLoad'[w] = wManifestLoad[w] /\ wNextWalId'[w] = wNextWalId[w]
        /\ wMachineData'[w] = wMachineData[w] /\ wReplayId'[w] = wReplayId[w]
    BY <2>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
  <2>c. /\ IvWInvS(VALIDATE_BEFORE_RETRY, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], wMachineData[w], wReplayId[w],
                ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                      VALIDATE_BEFORE_RETRY, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], ReadLastManifest, LastWalId, boundary.manifestId)
    BY <2>0, <2>1, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
  <2>t. TypeOK'
    BY <2>1, <2>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, TypeOK, IvGUnch, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
  <2>u. \A u \in Writers \ {w} : IvWLoc(u)
    BY <2>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
  <2>p. IvWInvP(w) /\ IvLocCondP(w)
    BY <2>n, <2>c, <2>1 DEF IvWInvP, IvLocCondP
  <2> QED BY <2>t, <2>u, <2>p, <2>1, IvLocalStep
<1>2. CASE wNextWalId[w] \notin DOMAIN wal
  <2>1. /\ wal' = IvAdd(wal, wNextWalId[w], [kind |-> FENCE, epoch |-> wEpoch[w]])
        /\ wState' = [wState EXCEPT ![w] = VALIDATE_BEFORE_REPLAY]
    BY <1>2, <1>d
  <2>2. IvGcVUnch /\ IvAuxUnch BY <1>u DEF IvGcVUnch, IvAuxUnch
  <2> QED BY <2>1, <2>2, <1>2, <1>d, <1>u, IvWFSucc
<1> QED BY <1>1, <1>2


LEMMA IvActApp ==
  ASSUME IvInv, NEW w \in Writers, NEW v \in Values, AppendEntryToWAL(w, v)
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0b. IvWFactsC(w) BY IvWFacts
<1>d. /\ wState[w] = READY
      /\ v \notin auxUsedValues
      /\ \/ /\ wNextWalId[w] \in DOMAIN wal
            /\ wState' = [wState EXCEPT ![w] = FENCED]
            /\ UNCHANGED <<wal, wNextWalId, wMachineData, auxUsedValues, auxWrittenEntries>>
         \/ /\ wNextWalId[w] \notin DOMAIN wal
            /\ wal' = IvAdd(wal, wNextWalId[w], [kind |-> DATA, epoch |-> wEpoch[w], value |-> v])
            /\ wNextWalId' = [wNextWalId EXCEPT ![w] = @ + 1]
            /\ wMachineData' = [wMachineData EXCEPT ![w] = Append(@, v)]
            /\ auxUsedValues' = auxUsedValues \union {v}
            /\ auxWrittenEntries' = Append(auxWrittenEntries, [walId |-> wNextWalId[w],
                                                               value |-> v])
            /\ wState' = wState
      /\ UNCHANGED <<gcVars, manifest, snapshot, boundary,
                     wEpoch, wManifest, wManifestLoad, wReplayId>>
  BY IvAppDec
<1>u. /\ gcType' = gcType /\ gcState' = gcState /\ gcLastWalId' = gcLastWalId
      /\ gcBoundary' = gcBoundary /\ gcManifest' = gcManifest
      /\ manifest' = manifest /\ snapshot' = snapshot /\ boundary' = boundary
      /\ wEpoch' = wEpoch /\ wManifest' = wManifest /\ wManifestLoad' = wManifestLoad
      /\ wReplayId' = wReplayId
  BY <1>d DEF gcVars
<1>1. CASE wNextWalId[w] \in DOMAIN wal
  <2>0. ~IvOwnS(wState[w], wManifest[w], wEpoch[w], ReadLastManifest)
    <3> SUFFICES ASSUME IvOwnS(wState[w], wManifest[w], wEpoch[w], ReadLastManifest) PROVE FALSE
      OBVIOUS
    <3>1. wNextWalId[w] = LastWalId + 1
      BY <1>d, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4 DEF IvWFactsC, IvWInvS, IvO_FrontS, IvNextS, IvPost
    <3>2. wNextWalId[w] <= LastWalId BY <1>1, <1>0a DEF IvBasicC, IvWalInv, IvL_Max
    <3> QED BY <3>1, <3>2, <1>0a, TLP!SMTT("r30") DEF IvBasicC
  <2>0b. wEpoch[w] < ReadLastManifest.writerEpoch
    BY <2>0, <1>d, <1>0b, <1>0a, IvDist1, IvDist2, IvDist3, IvDist4, TLP!SMTT("r30") DEF IvWFactsC, IvWInvS, IvW_EpS, IvOwnS, IvActive, IvBasicC, ManifestType
  <2>1. /\ wState[w] = READY
        /\ IvGUnch
        /\ wState' = [wState EXCEPT ![w] = FENCED]
        /\ wEpoch' = wEpoch /\ wManifest' = wManifest /\ wManifestLoad' = wManifestLoad
        /\ wNextWalId' = wNextWalId /\ wMachineData' = wMachineData /\ wReplayId' = wReplayId
    BY <1>1, <1>d, <1>u DEF IvGUnch
  <2>n. /\ wState'[w] = FENCED /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = wManifest[w]
        /\ wManifestLoad'[w] = wManifestLoad[w] /\ wNextWalId'[w] = wNextWalId[w]
        /\ wMachineData'[w] = wMachineData[w] /\ wReplayId'[w] = wReplayId[w]
    BY <2>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
  <2>c. /\ IvWInvS(FENCED, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], wMachineData[w], wReplayId[w],
                ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot, auxWrittenEntries)
        /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                      FENCED, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], ReadLastManifest, LastWalId, boundary.manifestId)
    BY <2>0, <2>0b, <2>1, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
  <2>t. TypeOK'
    BY <2>1, <2>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
    DEF IvBasicC, IvWFactsC, TypeOK, IvGUnch, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
  <2>u. \A u \in Writers \ {w} : IvWLoc(u)
    BY <2>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
  <2>p. IvWInvP(w) /\ IvLocCondP(w)
    BY <2>n, <2>c, <2>1 DEF IvWInvP, IvLocCondP
  <2> QED BY <2>t, <2>u, <2>p, <2>1, IvLocalStep
<1>2. CASE wNextWalId[w] \notin DOMAIN wal
  <2>1. /\ wal' = IvAdd(wal, wNextWalId[w], [kind |-> DATA, epoch |-> wEpoch[w], value |-> v])
        /\ wNextWalId' = [wNextWalId EXCEPT ![w] = @ + 1]
        /\ wMachineData' = [wMachineData EXCEPT ![w] = Append(@, v)]
        /\ auxUsedValues' = auxUsedValues \union {v}
        /\ auxWrittenEntries' = Append(auxWrittenEntries, [walId |-> wNextWalId[w], value |-> v])
        /\ wState' = wState
    BY <1>2, <1>d
  <2>2. IvGcVUnch BY <1>u DEF IvGcVUnch
  <2> QED BY <2>1, <2>2, <1>2, <1>d, <1>u, IvAppSucc
<1> QED BY <1>1, <1>2


LEMMA IvActWS ==
  ASSUME IvInv, NEW w \in Writers, WriteSnapshot(w)
  PROVE IvInv'
<1>0a. IvBasicC BY IvBasic
<1>0b. IvWFactsC(w) BY IvWFacts
<1>d. /\ wState[w] = READY
      /\ wMachineData[w] # <<>>
      /\ wNextWalId[w] - 1 >= wManifest[w].replayAfterWalId - 1
      /\ wNextWalId[w] - 1 \notin DOMAIN snapshot
      /\ snapshot' = IvAdd(snapshot, wNextWalId[w] - 1, wMachineData[w])
      /\ wState' = [wState EXCEPT ![w] = COMMIT_SNAPSHOT]
      /\ UNCHANGED <<gcVars, auxVars, wal, manifest, boundary, wEpoch, wManifest,
                     wManifestLoad, wNextWalId, wMachineData, wReplayId>>
  BY IvWSDec
<1>1. /\ wState[w] = READY
      /\ IvGUnchSn
      /\ wState' = [wState EXCEPT ![w] = COMMIT_SNAPSHOT]
      /\ wEpoch' = wEpoch /\ wManifest' = wManifest /\ wManifestLoad' = wManifestLoad
      /\ wNextWalId' = wNextWalId /\ wMachineData' = wMachineData /\ wReplayId' = wReplayId
  BY <1>d DEF IvGUnchSn, gcVars, auxVars
<1>2. wNextWalId[w] - 1 \in Nat
  BY <1>0b, TLP!SMTT("r30") DEF IvWFactsC, IvWInvS, IvW_NPosS
<1>3. /\ DOMAIN snapshot' = DOMAIN snapshot \cup {wNextWalId[w] - 1}
      /\ snapshot'[wNextWalId[w] - 1] = wMachineData[w]
      /\ \A k \in DOMAIN snapshot : snapshot'[k] = snapshot[k]
  <2>1. /\ DOMAIN IvAdd(snapshot, wNextWalId[w] - 1, wMachineData[w]) = DOMAIN snapshot \cup {wNextWalId[w] - 1}
        /\ (wNextWalId[w] - 1 \notin DOMAIN snapshot =>
              IvAdd(snapshot, wNextWalId[w] - 1, wMachineData[w])[wNextWalId[w] - 1] = wMachineData[w])
        /\ \A x \in DOMAIN snapshot : IvAdd(snapshot, wNextWalId[w] - 1, wMachineData[w])[x] = snapshot[x]
    BY IvAddFacts
  <2> QED BY <2>1, <1>d
<1>4. \A k \in DOMAIN snapshot : k \in DOMAIN snapshot' /\ snapshot'[k] = snapshot[k] BY <1>3
<1>n. /\ wState'[w] = COMMIT_SNAPSHOT /\ wEpoch'[w] = wEpoch[w] /\ wManifest'[w] = wManifest[w]
      /\ wManifestLoad'[w] = wManifestLoad[w] /\ wNextWalId'[w] = wNextWalId[w]
      /\ wMachineData'[w] = wMachineData[w] /\ wReplayId'[w] = wReplayId[w]
  BY <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvResetLoad
<1>c. /\ IvWInvS(COMMIT_SNAPSHOT, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], wMachineData[w], wReplayId[w],
              ReadLastManifest, LastWalId, boundary.manifestId, wal, snapshot', auxWrittenEntries)
      /\ IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                    COMMIT_SNAPSHOT, wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w], ReadLastManifest, LastWalId, boundary.manifestId)
  BY <1>1, <1>3, <1>0a, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
  DEF IvBasicC, IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_ChkS, IvW_ResetS, IvW_NPosS, IvW_EpS, IvW_EpEqS, IvW_EpValS, IvW_CBS, IvW_FenS, IvW_NxAS, IvW_NxBS, IvW_ClaimS, IvW_FrontS, IvW_HistS, IvW_NFS, IvO_ManS, IvO_RepS, IvO_FrontS, IvO_ValidS, IvO_NFS, IvO_ReplayS, IvO_CommitS, IvW_NotNFS, IvOwnS, IvWillPassS, IvNextS, IvLivePreS, IvLivePostS, IvActive, IvValidate, IvPost, IvPreSt, IvResetLoad, IvLocCondS, IvWStates, IvLdType, ManifestType
<1>t. TypeOK'
  BY <1>2, <1>3, <1>1, <1>n, <1>0a, <1>0b, SentinelDomain, TLP!SMTT("r30")
  DEF IvBasicC, IvWFactsC, TypeOK, IvGUnchSn, IvWStates, IvLdType, IvResetLoad, MachineDataType, ManifestType
<1>u. \A u \in Writers \ {w} : IvWLoc(u)
  BY <1>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, TypeOK, IvWLoc
<1>p. IvWInvPS(w) /\ IvLocCondP(w)
  BY <1>n, <1>c, <1>1, <1>4 DEF IvWInvPS, IvLocCondP
<1> QED BY <1>t, <1>u, <1>p, <1>1, <1>4, IvLocalStepSnap

\* ---------------- the inductive step and the safety corollaries ----------------

LEMMA IvStutter ==
  ASSUME IvInv, UNCHANGED vars
  PROVE IvInv'
<1>1. /\ manifest' = manifest /\ boundary' = boundary /\ wal' = wal /\ snapshot' = snapshot
      /\ wState' = wState /\ wEpoch' = wEpoch /\ wManifest' = wManifest
      /\ wManifestLoad' = wManifestLoad /\ wNextWalId' = wNextWalId
      /\ wMachineData' = wMachineData /\ wReplayId' = wReplayId
      /\ gcType' = gcType /\ gcState' = gcState /\ gcLastWalId' = gcLastWalId
      /\ gcBoundary' = gcBoundary /\ gcManifest' = gcManifest
      /\ auxUsedValues' = auxUsedValues /\ auxWrittenEntries' = auxWrittenEntries
  BY DEF vars, storeVars, writerVars, gcVars, auxVars
<1>2. PICK w \in Writers : TRUE BY FiniteDomains
<1>3. TypeOK'
  <2>1. TypeOK BY DEF IvInv
  <2> QED BY <2>1, <1>1 DEF TypeOK
<1>4. IvGUnch BY <1>1 DEF IvGUnch
<1>5. \A u \in Writers \ {w} : IvWLoc(u) BY <1>1 DEF IvWLoc
<1>6. IvWInvP(w) /\ IvLocCondP(w)
  <2>1. IvWInv(w) BY DEF IvInv
  <2>2. IvLocCondS(wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                   wState[w], wEpoch[w], wManifest[w], wManifestLoad[w], wNextWalId[w],
                   ReadLastManifest, LastWalId, boundary.manifestId)
    BY DEF IvLocCondS
  <2> QED BY <2>1, <2>2, <1>1 DEF IvWInvP, IvLocCondP, IvWInv
<1> QED BY <1>2, <1>3, <1>4, <1>5, <1>6, IvLocalStep

LEMMA IvStep ==
  ASSUME IvInv, [Next]_vars
  PROVE IvInv'
<1>1. CASE UNCHANGED vars BY <1>1, IvStutter
<1>2. CASE \E w \in Writers :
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
  <2> PICK w \in Writers :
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
    BY <1>2
  <2>1. CASE StartWriter(w) BY <2>1, IvActStart
  <2>2. CASE FindNextWalId(w) BY <2>2, IvActFindNext
  <2>3. CASE ClaimEpoch(w) BY <2>3, IvActClaim
  <2>4. CASE CheckBoundary(w) BY <2>4, IvActCheck
  <2>5. CASE WriteFenceWalEntry(w) BY <2>5, IvActWF
  <2>6. CASE ValidateEpochBeforeWalFenceRetry(w) BY <2>6, IvActVRetry
  <2>7. CASE ValidateEpochBeforeReplay(w) BY <2>7, IvActVReplay
  <2>8. CASE LoadSnapshot(w) BY <2>8, IvActLoadSnap
  <2>9. CASE ReplayWAL(w) BY <2>9, IvActReplay
  <2>10. CASE ValidateEpochAfterReplay(w) BY <2>10, IvActVAfter
  <2>11. CASE ValidateBeforeNotFound(w) BY <2>11, IvActVNotFound
  <2>12. CASE \E v \in Values : AppendEntryToWAL(w, v)
    <3> PICK v \in Values : AppendEntryToWAL(w, v) BY <2>12
    <3> QED BY IvActApp
  <2>13. CASE WriteSnapshot(w) BY <2>13, IvActWS
  <2>14. CASE CommitSnapshot(w) BY <2>14, IvActCom
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12,
             <2>13, <2>14
<1>3. CASE \E gc \in GarbageCollectors :
             \/ StartGC(gc)
             \/ LoadGcBoundary(gc)
             \/ ComputeMaxManifestId(gc)
             \/ AdvanceGcBoundary(gc)
             \/ DeleteManifest(gc)
             \/ FindLastWalId(gc)
             \/ DeleteWalEntry(gc)
             \/ DeleteSnapshot(gc)
  <2> PICK gc \in GarbageCollectors :
             \/ StartGC(gc)
             \/ LoadGcBoundary(gc)
             \/ ComputeMaxManifestId(gc)
             \/ AdvanceGcBoundary(gc)
             \/ DeleteManifest(gc)
             \/ FindLastWalId(gc)
             \/ DeleteWalEntry(gc)
             \/ DeleteSnapshot(gc)
    BY <1>3
  <2>1. CASE StartGC(gc) BY <2>1, IvActStartGC
  <2>2. CASE LoadGcBoundary(gc) BY <2>2, IvActLoadGc
  <2>3. CASE ComputeMaxManifestId(gc) BY <2>3, IvActComputeGc
  <2>4. CASE AdvanceGcBoundary(gc) BY <2>4, IvActAdvanceGc
  <2>5. CASE DeleteManifest(gc) BY <2>5, IvActDelManifest
  <2>6. CASE FindLastWalId(gc) BY <2>6, IvActFindLastGc
  <2>7. CASE DeleteWalEntry(gc) BY <2>7, IvActDelWal
  <2>8. CASE DeleteSnapshot(gc) BY <2>8, IvActDelSnap
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8
<1> QED BY <1>1, <1>2, <1>3 DEF Next

LEMMA IvSpecInv == Spec => []IvInv
<1>1. Init => IvInv BY IvInitInv
<1>2. IvInv /\ [Next]_vars => IvInv' BY IvStep
<1> QED BY <1>1, <1>2, TLP!PTL DEF Spec

LEMMA IvImpValid == IvInv => ValidWriters
<1> SUFFICES ASSUME IvInv PROVE ValidWriters OBVIOUS
<1>0a. IvBasicC BY IvBasic
<1>1. \A w \in Writers : wState[w] \notin {NOT_FOUND, ILLEGAL_STATE}
  <2> SUFFICES ASSUME NEW w \in Writers PROVE wState[w] \notin {NOT_FOUND, ILLEGAL_STATE}
    OBVIOUS
  <2>1. IvWFactsC(w) BY IvWFacts
  <2> QED BY <2>1, IvDist1, IvDist2, IvDist3, IvDist4
          DEF IvWFactsC, IvWInvS, IvW_NotNFS, IvWStates
<1>2. \E w \in Writers : wState[w] # FENCED
  <2>1. CASE ReadLastManifest.writerEpoch >= 1
    <3>1. PICK w \in Writers : IvOwn(w) BY <2>1, <1>0a DEF IvBasicC, IvPairInv, IvP_Ex
    <3>2. wState[w] # FENCED
      BY <3>1, IvDist1, IvDist2, IvDist3, IvDist4 DEF IvOwn, IvOwnS, IvActive
    <3> QED BY <3>2
  <2>2. CASE ~(ReadLastManifest.writerEpoch >= 1)
    <3>1. ReadLastManifest.writerEpoch = 0 BY <2>2, <1>0a, TLP!SMTT("r30") DEF IvBasicC, ManifestType
    <3>2. PICK w \in Writers : TRUE BY FiniteDomains
    <3>3. IvWFactsC(w) BY IvWFacts
    <3>4. wState[w] = FENCED => wEpoch[w] < ReadLastManifest.writerEpoch
      BY <3>3 DEF IvWFactsC, IvWInvS, IvW_FenS
    <3>5. wEpoch[w] \in Nat BY <3>3 DEF IvWFactsC
    <3> QED BY <3>1, <3>4, <3>5, TLP!SMTT("r30")
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2 DEF ValidWriters

LEMMA IvImpCMD == IvInv => ConsistentMachineData
<1> SUFFICES ASSUME IvInv PROVE ConsistentMachineData OBVIOUS
<1>0a. IvBasicC BY IvBasic
<1>h. \A i \in 1..Len(auxWrittenEntries) : auxWrittenEntries[i].walId \in Nat
  BY <1>0a, IvHTyp DEF IvBasicC, TypeOK
<1> SUFFICES ASSUME NEW w \in Writers, wState[w] \in {READY, COMMIT_SNAPSHOT}
             PROVE /\ PrefixOf(wMachineData[w], auxWrittenEntries)
                   /\ IF wManifest[w].id = LastManifestId
                      THEN Len(wMachineData[w]) = Len(auxWrittenEntries)
                      ELSE TRUE
  BY DEF ConsistentMachineData
<1>0b. IvWFactsC(w) BY IvWFacts
<1>t. /\ wMachineData[w] \in Seq(Values) /\ wNextWalId[w] \in Nat /\ wNextWalId[w] \in Int
      /\ auxWrittenEntries \in Seq(HistoryEntryType)
  BY <1>0b, <1>0a DEF IvWFactsC, IvBasicC, TypeOK
<1>1. IvHPh(wMachineData[w], wNextWalId[w], auxWrittenEntries)
  BY <1>0b DEF IvWFactsC, IvWInvS, IvW_HistS
<1>2. PrefixOf(wMachineData[w], auxWrittenEntries)
  BY <1>1, <1>t, IvHPPrefix
<1>3. wManifest[w].id = LastManifestId => Len(wMachineData[w]) = Len(auxWrittenEntries)
  <2> SUFFICES ASSUME wManifest[w].id = LastManifestId
               PROVE Len(wMachineData[w]) = Len(auxWrittenEntries)
    OBVIOUS
  <2>1. /\ wManifest[w] # NIL /\ wManifest[w] \in ManifestType
        /\ wManifest[w].id >= 1 /\ wManifest[w].id <= ReadLastManifest.id
        /\ (wManifest[w].id = ReadLastManifest.id => wManifest[w] = ReadLastManifest)
        /\ wManifest[w].writerEpoch = wEpoch[w]
    BY <1>0b, IvDist1, IvDist2, IvDist3, IvDist4, SentinelDomain, TLP!SMTT("r30")
    DEF IvWFactsC, IvWInvS, IvW_NilS, IvW_ManS, IvW_EpEqS, IvActive, IvValidate
  <2>2. wManifest[w] = ReadLastManifest
    BY <2>1, <1>0a, TLP!SMTT("r30") DEF IvBasicC, ManifestType
  <2>3. IvOwn(w)
    BY <2>1, <2>2, IvDist1, IvDist2, IvDist3, IvDist4 DEF IvOwn, IvOwnS, IvActive
  <2>4. wNextWalId[w] = LastWalId + 1
    BY <2>3, <1>0b, IvDist1, IvDist2, IvDist3, IvDist4
    DEF IvWFactsC, IvWInvS, IvO_FrontS, IvOwn, IvPost, IvNextS
  <2>5. \A i \in 1..Len(auxWrittenEntries) : auxWrittenEntries[i].walId < wNextWalId[w]
    BY <2>4, <1>h, <1>0a, TLP!SMTT("r30") DEF IvBasicC, IvWalInv, IvL_HRange
  <2> QED BY <2>5, <1>1, <1>t, IvHPFull
<1> QED BY <1>2, <1>3

LEMMA IvImpMRCL == IvInv => ManifestRepresentsCommittedLog
<1> SUFFICES ASSUME IvInv PROVE ManifestRepresentsCommittedLog OBVIOUS
<1>0a. IvBasicC BY IvBasic
<1> DEFINE R == ReadLastManifest.replayAfterWalId
<1> DEFINE snap == IF R - 1 = 0 THEN << >> ELSE snapshot[R - 1]
<1> DEFINE hist == auxWrittenEntries
<1>1. R \in Nat /\ R >= 1 /\ R \in Int
  BY <1>0a DEF IvBasicC, ManifestType, IvManInv, IvM_Rep
<1>2. hist \in Seq(HistoryEntryType) BY <1>0a DEF IvBasicC, TypeOK
<1>3. \A i \in 1..Len(hist) : hist[i].walId \in Nat /\ hist[i].value \in Values
  BY <1>2, IvHTyp
<1>4. snap \in Seq(Values) /\ IvHPh(snap, R, hist)
  <2>1. CASE R = 1
    <3>1. snap = << >> BY <2>1
    <3>2. \A i \in 1..Len(hist) : hist[i].walId >= 1
      BY <1>0a DEF IvBasicC, IvWalInv, IvL_HRange
    <3>3. IvHPh(<< >>, 1, hist) BY <3>2, <1>2, IvHPEmpty
    <3> QED BY <3>1, <3>3, <2>1
  <2>2. CASE R # 1
    <3>1. R - 1 \in DOMAIN snapshot /\ IvHPh(snapshot[R - 1], R, hist)
      BY <2>2, <1>0a DEF IvBasicC, IvWalInv, IvL_Snap
    <3>2. snap = snapshot[R - 1] BY <2>2, <1>1, TLP!SMTT("r30")
    <3>3. snapshot[R - 1] \in Seq(Values) BY <3>1, <1>0a DEF IvBasicC, TypeOK
    <3> QED BY <3>1, <3>2, <3>3
  <2> QED BY <2>1, <2>2
<1>5. PrefixOf(snap, hist) BY <1>4, <1>1, <1>2, IvHPPrefix
<1>6. \A i \in 1..Len(hist) :
        \/ /\ hist[i].walId < R
           /\ snap[i] = hist[i].value
        \/ /\ hist[i].walId >= R
           /\ wal[hist[i].walId].kind = DATA
           /\ wal[hist[i].walId].value = hist[i].value
  <2> SUFFICES ASSUME NEW i \in 1..Len(hist)
               PROVE \/ /\ hist[i].walId < R
                        /\ snap[i] = hist[i].value
                     \/ /\ hist[i].walId >= R
                        /\ wal[hist[i].walId].kind = DATA
                        /\ wal[hist[i].walId].value = hist[i].value
    OBVIOUS
  <2>1. CASE hist[i].walId < R
    <3>1. i \in 1..Len(snap) BY <2>1, <1>4, <1>3, <1>1, TLP!SMTT("r30") DEF IvHPh
    <3>2. snap[i] = hist[i].value BY <3>1, <1>4 DEF IvHPh
    <3> QED BY <2>1, <3>2
  <2>2. CASE ~(hist[i].walId < R)
    <3>1. hist[i].walId >= R BY <2>2, <1>3, <1>1, TLP!SMTT("r30")
    <3>2. wal[hist[i].walId].kind = DATA /\ wal[hist[i].walId].value = hist[i].value
      BY <3>1, <1>0a DEF IvBasicC, IvWalInv, IvL_WH
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>1, <2>2
<1> QED BY <1>5, <1>6 DEF ManifestRepresentsCommittedLog
\* END AGENT HELPERS

THEOREM TypeOKInvariant == Spec => []TypeOK
\* BEGIN AGENT PROOF SlateDBWAL/SlateDBWALProof_TypeOKInvariant.tla
<1>1. IvInv => TypeOK BY DEF IvInv
<1> QED BY <1>1, IvSpecInv, TLP!PTL
\* END AGENT PROOF SlateDBWAL/SlateDBWALProof_TypeOKInvariant.tla

THEOREM ValidWritersInvariant == Spec => []ValidWriters
\* BEGIN AGENT PROOF SlateDBWAL/SlateDBWALProof_ValidWritersInvariant.tla
<1>1. IvInv => ValidWriters BY IvImpValid
<1> QED BY <1>1, IvSpecInv, TLP!PTL
\* END AGENT PROOF SlateDBWAL/SlateDBWALProof_ValidWritersInvariant.tla

THEOREM ConsistentMachineDataInvariant == Spec => []ConsistentMachineData
\* BEGIN AGENT PROOF SlateDBWAL/SlateDBWALProof_ConsistentMachineDataInvariant.tla
<1>1. IvInv => ConsistentMachineData BY IvImpCMD
<1> QED BY <1>1, IvSpecInv, TLP!PTL
\* END AGENT PROOF SlateDBWAL/SlateDBWALProof_ConsistentMachineDataInvariant.tla

THEOREM ManifestRepresentsCommittedLogInvariant == Spec => []ManifestRepresentsCommittedLog
\* BEGIN AGENT PROOF SlateDBWAL/SlateDBWALProof_ManifestRepresentsCommittedLogInvariant.tla
<1>1. IvInv => ManifestRepresentsCommittedLog BY IvImpMRCL
<1> QED BY <1>1, IvSpecInv, TLP!PTL
\* END AGENT PROOF SlateDBWAL/SlateDBWALProof_ManifestRepresentsCommittedLogInvariant.tla
====
