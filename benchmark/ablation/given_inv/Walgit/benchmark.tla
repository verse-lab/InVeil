---- MODULE WalgitProof ----
EXTENDS WalgitProofDefs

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

GivenInvariant == WInv

\* BEGIN AGENT HELPERS
\* END AGENT HELPERS

THEOREM TypeOKInvariant == /\ (Spec => []TypeOK)
    /\ (GivenInvariant => TypeOK)
    /\ (Init => GivenInvariant)
    /\ ([][GivenInvariant /\ Next => GivenInvariant']_vars)
\* BEGIN AGENT PROOF Walgit/WalgitProof_TypeOKInvariant.tla
PROOF OMITTED
\* END AGENT PROOF Walgit/WalgitProof_TypeOKInvariant.tla

THEOREM ValidReplicasInvariant == /\ (Spec => []ValidReplicas)
    /\ (GivenInvariant => ValidReplicas)
\* BEGIN AGENT PROOF Walgit/WalgitProof_ValidReplicasInvariant.tla
PROOF OMITTED
\* END AGENT PROOF Walgit/WalgitProof_ValidReplicasInvariant.tla

THEOREM ValidManifestInvariant == /\ (Spec => []ValidManifest)
    /\ (GivenInvariant => ValidManifest)
\* BEGIN AGENT PROOF Walgit/WalgitProof_ValidManifestInvariant.tla
PROOF OMITTED
\* END AGENT PROOF Walgit/WalgitProof_ValidManifestInvariant.tla

THEOREM ValidLogSegmentsInvariant == /\ (Spec => []ValidLogSegments)
    /\ (GivenInvariant => ValidLogSegments)
\* BEGIN AGENT PROOF Walgit/WalgitProof_ValidLogSegmentsInvariant.tla
PROOF OMITTED
\* END AGENT PROOF Walgit/WalgitProof_ValidLogSegmentsInvariant.tla

THEOREM ReplicaStateIsCommittedPrefixInvariant == /\ (Spec => []ReplicaStateIsCommittedPrefix)
    /\ (GivenInvariant => ReplicaStateIsCommittedPrefix)
\* BEGIN AGENT PROOF Walgit/WalgitProof_ReplicaStateIsCommittedPrefixInvariant.tla
PROOF OMITTED
\* END AGENT PROOF Walgit/WalgitProof_ReplicaStateIsCommittedPrefixInvariant.tla

THEOREM ManifestRepresentsCommittedStateInvariant == /\ (Spec => []ManifestRepresentsCommittedState)
    /\ (GivenInvariant => ManifestRepresentsCommittedState)
\* BEGIN AGENT PROOF Walgit/WalgitProof_ManifestRepresentsCommittedStateInvariant.tla
PROOF OMITTED
\* END AGENT PROOF Walgit/WalgitProof_ManifestRepresentsCommittedStateInvariant.tla

THEOREM ConsistentReadsInvariant == /\ (Spec => []ConsistentReads)
    /\ (GivenInvariant => ConsistentReads)
\* BEGIN AGENT PROOF Walgit/WalgitProof_ConsistentReadsInvariant.tla
PROOF OMITTED
\* END AGENT PROOF Walgit/WalgitProof_ConsistentReadsInvariant.tla
====
