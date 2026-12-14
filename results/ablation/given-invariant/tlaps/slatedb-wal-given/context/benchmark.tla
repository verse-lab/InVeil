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
\* END AGENT HELPERS

THEOREM TypeOKInvariant == /\ (Spec => []TypeOK)
    /\ (GivenInvariant => TypeOK)
    /\ (Init => GivenInvariant)
    /\ ([][GivenInvariant /\ Next => GivenInvariant']_vars)
\* BEGIN AGENT PROOF SlateDBWAL/SlateDBWALProof_TypeOKInvariant.tla
PROOF OMITTED
\* END AGENT PROOF SlateDBWAL/SlateDBWALProof_TypeOKInvariant.tla

THEOREM ValidWritersInvariant == /\ (Spec => []ValidWriters)
    /\ (GivenInvariant => ValidWriters)
\* BEGIN AGENT PROOF SlateDBWAL/SlateDBWALProof_ValidWritersInvariant.tla
PROOF OMITTED
\* END AGENT PROOF SlateDBWAL/SlateDBWALProof_ValidWritersInvariant.tla

THEOREM ConsistentMachineDataInvariant == /\ (Spec => []ConsistentMachineData)
    /\ (GivenInvariant => ConsistentMachineData)
\* BEGIN AGENT PROOF SlateDBWAL/SlateDBWALProof_ConsistentMachineDataInvariant.tla
PROOF OMITTED
\* END AGENT PROOF SlateDBWAL/SlateDBWALProof_ConsistentMachineDataInvariant.tla

THEOREM ManifestRepresentsCommittedLogInvariant == /\ (Spec => []ManifestRepresentsCommittedLog)
    /\ (GivenInvariant => ManifestRepresentsCommittedLog)
\* BEGIN AGENT PROOF SlateDBWAL/SlateDBWALProof_ManifestRepresentsCommittedLogInvariant.tla
PROOF OMITTED
\* END AGENT PROOF SlateDBWAL/SlateDBWALProof_ManifestRepresentsCommittedLogInvariant.tla
====
