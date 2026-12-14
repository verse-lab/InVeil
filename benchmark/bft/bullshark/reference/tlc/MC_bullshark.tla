--------------------------- MODULE MC_bullshark ---------------------------
(***************************************************************************)
(* Not upstream: the TLC harness of the Veil port. It checks the repaired  *)
(* copy of the spec (EventuallySyncBullSharkSpecifcation.tla, this         *)
(* directory). Overrides, as in the DAG-Rider harness:                     *)
(*  - InAddedVertex and UntilAddedVertex range over the vertices of dag[p] *)
(*    instead of VertexSet: a member v of either has dag[p][r][v.source]   *)
(*    = v, so it is one of them; the same sets, without enumerating        *)
(*    VertexSet.                                                           *)
(*  - LeaderConsistency and LeaderMonotonicity are checked as MC copies    *)
(*    with IsPrefix in Len/SubSeq form (MCIsPrefix): SequenceOps'          *)
(*    \E u \in Seq(Range(t)) is the same relation over an infinite set.   *)
(*    (Overriding IsPrefix with [SequenceOps] makes TLC 2.19 lose the     *)
(*    INSTANCE's variables.)                                              *)
(*  - ChooseLeader is MCChooseLeader.                                      *)
(*  - ProcessorSet (1..NumProcessors, in both modules) is MCProcs, as many *)
(*    model values: TLC cannot evaluate ProcSetAsm ("History" \notin 1..N *)
(*    compares a string with integers), and the spec uses processes only  *)
(*    by equality, so the renaming changes no count.                      *)
(*  - MCNext conjoins, before each action, the UNCHANGED of the leader-    *)
(*    consensus variables that the action leaves unchanged in the branch  *)
(*    it takes (MCKeep...; for NextRoundTn, a disjunction over the        *)
(*    decisions it may take). The action implies it, so the conjunction is *)
(*    the action. TLC cannot assign a variable through an INSTANCE's      *)
(*    UNCHANGED LeaderConsensus!vars (not even TLC 2026.12), only check   *)
(*    it once the variable is assigned; the spec assigns them only so.    *)
(*  - MCNext is Next with each quantifier moved to the disjunct that uses  *)
(*    it; ReceiveVertexTn's (q, r, v) and AddVertexTn's v range over the   *)
(*    messages and buffer that their first conjuncts require them to be    *)
(*    in, and FaultyBcastTn's v over MCByzVertices (the one restriction).  *)
(*    Next's q ranges over MCSenders(p): ProcessorSet in the repaired copy *)
(*    (MCOwnDelivery = TRUE); ProcessorSet \ {p}, the source's quantifier, *)
(*    with MCOwnDelivery = FALSE (the receive-defect evidence).            *)
(***************************************************************************)
EXTENDS EventuallySyncBullSharkSpecifcation, TLC

CONSTANT MCProcs, MCLeader1, MCLeader2, MCByzBlock, MCOwnDelivery, MCNilExcluded

(* The added assumption "Nil" \notin BlockSet (../../PORTING_NOTES.md). Every cfg sets  *)
(* MCNilExcluded = TRUE except MC_nil_n2w1b1, which violates the assumption on purpose. *)
ASSUME NilNotInBlockSetAsm == MCNilExcluded => "Nil" \notin BlockSet

MCSenders(p) == IF MCOwnDelivery THEN ProcessorSet ELSE ProcessorSet \ {p}

(* Wave 1's leader is MCLeader1, every later wave's MCLeader2. *)
MCChooseLeader(w) == IF w = 1 THEN MCLeader1 ELSE MCLeader2

MCInAddedVertex(p, r) ==
   IF r \in RoundSet
   THEN {v \in {dag[p][r][q] : q \in ProcessorSet} :
            v \in VertexSet /\ v.round = r /\ dag[p][r][v.source] = v}
   ELSE {}

MCUntilAddedVertex(p, r) ==
   {v \in {dag[p][k][q] : k \in RoundSet \cap 0..r, q \in ProcessorSet} :
       v \in VertexSet /\ v.round <= r /\ dag[p][v.round][v.source] = v}

MCIsPrefix(s, t) == Len(s) <= Len(t) /\ SubSeq(t, 1, Len(s)) = s

MCLeaderConsistency ==
   \A p, q \in ProcessorSet:
      p \notin faultyLC /\ q \notin faultyLC /\ decidedWave[p] <= decidedWave[q] =>
         MCIsPrefix(leaderSeq[p].current, leaderSeq[q].current)

MCLeaderMonotonicity ==
   \A p \in ProcessorSet: p \notin faultyLC =>
      MCIsPrefix(leaderSeq[p].last, leaderSeq[p].current)

(* The restriction: a faulty process broadcasts only round-1 vertices with  *)
(* block MCByzBlock, no weak edges, and 2f or 2f+1 strong edges to round-0  *)
(* vertices: the ones an honest receiver accepts (2f+1) and, for f >= 1,    *)
(* ones it rejects (2f), tagged with any round.                            *)
MCByzVertices ==
   {[round |-> 1, source |-> s, block |-> MCByzBlock, strongedges |-> E, weakedges |-> {}] :
       s \in ProcessorSet,
       E \in {E \in SUBSET ZeroRoundVertexSet : Cardinality(E) \in {2*f, 2*f+1}}}

LCVars == <<commitWithRef, decidedWave, leaderReachablity, leaderSeq, faultyLC>>

(* TryCommiting's condition at NextRoundTn (round 2w, w = round \div 2). *)
MCTry(p) ==
   /\ round[p] > 0 /\ round[p] % 2 = 0
   /\ Cardinality({u \in InAddedVertex(p, round[p]) : WaveLeader(p, round[p] \div 2) \in u.strongedges}) > f

(* NextRoundTn leaves commitWithRef, leaderReachablity and faultyLC unchanged, and either leaves  *)
(* decidedWave and leaderSeq unchanged or sets them as UpdateDecidedWaveTn(p, w) does for some    *)
(* wave w. This does not restate TryCommiting's condition, so the same harness checks the         *)
(* repaired copy, the commit-defect copy (whose UNCHANGED LeaderConsensus!vars then rejects the   *)
(* second disjunct) and the mutant.                                                               *)
MCKeepNextRound(p) ==
   /\ UNCHANGED <<commitWithRef, leaderReachablity, faultyLC>>
   /\ \/ UNCHANGED <<decidedWave, leaderSeq>>
      \/ \E w \in WaveSet :
            /\ decidedWave' = [decidedWave EXCEPT ![p] = w]
            /\ leaderSeq' = [leaderSeq EXCEPT
                  ![p] = [current |-> commitWithRef[p][w], last |-> leaderSeq[p].current]]

(* AddVertexTn changes commitWithRef and leaderReachablity exactly when it calls UpdateWaveTn. *)
MCKeepAdd(p, v) ==
   IF p \notin faulty /\ v.round % 2 = 1 /\ v.source = ChooseLeader((v.round \div 2)+1)
   THEN UNCHANGED <<decidedWave, leaderSeq, faultyLC>>
   ELSE UNCHANGED LCVars

(* No faulty broadcast: the runs compared with Veil, whose search does not take FaultyBcastTn. *)
MCNoByzVertices == {}

(* For the mutation check: the MCByzVertices that ReceiveVertexTn's 2f+1 guard turns away at a *)
(* correct receiver (2f strong edges), so that the guard decides which receives fire.           *)
MCByzRejected ==
   {[round |-> 1, source |-> s, block |-> MCByzBlock, strongedges |-> E, weakedges |-> {}] :
       s \in ProcessorSet, E \in {E \in SUBSET ZeroRoundVertexSet : Cardinality(E) = 2*f}}

(* Next's \E q \in MCSenders(p) and \E b \in BlockSet guard every disjunct. *)
MCDomain(p) == MCSenders(p) # {} /\ BlockSet # {}

MCNext ==
   \E p \in ProcessorSet :
      /\ MCDomain(p)
      /\ \/ \E b \in BlockSet : UNCHANGED LCVars /\ ProposeTn(p, b)
         \/ MCKeepNextRound(p) /\ NextRoundTn(p)
         \/ \E m \in broadcastNetwork[p] :
               /\ m.sender \in MCSenders(p)
               /\ m.inRound \in RoundSet
               /\ m.vertex \in VertexSet
               /\ UNCHANGED LCVars
               /\ ReceiveVertexTn(p, m.sender, m.inRound, m.vertex)
         \/ \E v \in buffer[p] : v \in VertexSet /\ MCKeepAdd(p, v) /\ AddVertexTn(p, v)
         \/ UNCHANGED <<commitWithRef, decidedWave, leaderReachablity, leaderSeq>> /\ ProcessFailureTn(p)
         \/ \E v \in MCByzVertices, r \in RoundSet : UNCHANGED LCVars /\ FaultyBcastTn(p, v, r)

MCSpec == Init /\ [][MCNext]_vars

(* Witnesses, expected to be violated: a commit, and a faulty broadcast. *)
NoCommit == \A p \in ProcessorSet : decidedWave[p] = 0
NoFaultyBcast == \A p \in faulty : \A r \in RoundSet \ {0} : ~broadcastRecord[p][r]
(* For the mutation check: no proposal, so only failures, faulty broadcasts, receives and adds. *)
NoProposals == \A p \in ProcessorSet : blocksToPropose[p] = <<>>
(* TryCommiting's condition for wave w, with NextRoundTn's guards: p's move out of round 2w would decide w. *)
MCCommitDue(p) ==
   /\ MCTry(p) /\ round[p] + 1 \in RoundSet
   /\ Cardinality(InAddedVertex(p, round[p])) > 2*f
   /\ blocksToPropose[p] # <<>>
NoCommitDue == \A p \in ProcessorSet \ faulty : ~MCCommitDue(p)
(* Bounds the proposals, for the deep commit search only. *)
ProposalBound == \A p \in ProcessorSet : Len(blocksToPropose[p]) <= 1
=============================================================================
