------------------------------ MODULE MC_cm ------------------------------
(* Not upstream: the TLC harness of the InVeil port (../../PORTING_NOTES.md,  *)
(* "TLC harness"). It EXTENDS the repaired copy CordialMinersSpecification.tla *)
(* here, or, through run.sh's SPEC, one of the copies with a defect.          *)
EXTENDS CordialMinersSpecification, TLC

CONSTANT MCBlocks, MCLeader1, MCLeader2

MCChooseLeader(x) == IF x = 1 THEN MCLeader1 ELSE MCLeader2

(* One vertex of each process out of the previous level L. *)
MCParents(L) == {P \in SUBSET L : \A q \in Proc : Cardinality({z \in P : z.source = q}) = 1}

(* VertexSet is a CONSTANT of the source: any set meeting DVinVSAs and      *)
(* VertexSetTypeAs is an instance. Here: the dummy vertices at round 0, and *)
(* at round r >= 1 every vertex of any source and block in MCBlocks whose   *)
(* parents are one round-(r-1) vertex of each process.                      *)
MCLvl[x \in Rounds] ==
  IF x = 0 THEN {DummyVertex(p) : p \in Proc}
  ELSE {[block |-> b, source |-> p, round |-> x, parents |-> P] :
          p \in Proc, b \in MCBlocks, P \in MCParents(MCLvl[x-1])}
MCVertexSet == UNION {MCLvl[x] : x \in Rounds}

(* Observes, through each vertex's causal history computed once: Observes(v, u)  *)
(* iff v = u, or v.round # 0 and some parent observes u. Inside an action, TLC  *)
(* would branch on the recursive \E and generate each successor once per path. *)
MCHist[v \in VertexSet] ==
  IF v.round = 0 THEN {v} ELSE {v} \cup UNION {MCHist[x] : x \in v.parents}
MCObserves(v, u) == u \in MCHist[v]

Sources(S) == {q \in Proc : \E z \in S : z.source = q}

(* Equivalent to Ratifies: some A \subseteq S with exactly n-f sources exists *)
(* iff S = {z : Observes(v,z) /\ Approves(z,u)} has at least n-f sources.     *)
MCRatifies(v, u) ==
  Cardinality(Sources({z \in VertexSet : Observes(v, z) /\ Approves(z, u)})) >= n-f

(* TLC cannot compare the string "Nil" with a record (in "Nil" \in VertexSet,  *)
(* or ratifiedVertex = "Nil" once a vertex is stored): IsNil compares the     *)
(* printed forms. ratifiedVertex holds "Nil" (Init) or a vertex (RatifyVertexTn). *)
IsNil(x) == ToString(x) = ToString("Nil")
MCInVS(x) == ~IsNil(x) /\ x \in VertexSet

(* Equivalent to ReadyWave's condition, by the same argument for Q. *)
MCReadyCond(p, x) ==
  /\ MCInVS(dag[p][5*x-4][ChooseLeader(x)].ratifiedVertex)
  /\ Cardinality(Sources({u \in VertexSet :
        Ratifies(u, dag[p][5*x-4][ChooseLeader(w)].ratifiedVertex)})) >= n-f

MCReadyWave(p, x) ==
  IF MCReadyCond(p, x)
  THEN LeaderConsensus!UpdateDecidedWaveTn(p, x)
  ELSE UNCHANGED LeaderConsensus!vars

MCSafetyInv ==
  \A p \in Proc, q \in Proc, x \in Rounds, o \in Proc:
     (/\ p \notin faulty
      /\ ~IsNil(dag[p][x][o].ratifiedVertex)
      /\ q \notin faulty
      /\ ~IsNil(dag[q][x][o].ratifiedVertex))
       => dag[p][x][o].ratifiedVertex = dag[q][x][o].ratifiedVertex

LCVars == <<commitWithRef, decidedWave, leaderReachablity, leaderSeq, faultyLC>>

MCKeepAdd(p, v) ==
  IF p \notin faulty /\ v.source = p /\ v.round > 0 /\ (v.round % 5) = 0
     /\ MCReadyCond(p, v.round \div 5)
  THEN UNCHANGED <<commitWithRef, leaderReachablity, faultyLC>>
  ELSE UNCHANGED LCVars

MCKeepRatify(p, v) ==
  IF v.round % 5 = 1 /\ v.source = ChooseLeader((v.round \div 5)+1)
  THEN UNCHANGED <<decidedWave, leaderSeq, faultyLC>>
  ELSE UNCHANGED LCVars

AddedVertices(p) == UNION {dag[p][x][q].vertices : x \in Rounds, q \in Proc}

(* Next, with each quantifier moved to the disjunct that reads it. A ranges *)
(* over the subsets of p's added vertices: RatifyVertexTn requires          *)
(* \A u \in A : u \in dag[p][u.round][u.source].vertices.                    *)
(* RatifyVertexTn with its parameter A eliminated: A changes no variable, and *)
(* some A \subseteq AddedVertices(p) with exactly n-f sources whose members    *)
(* all approve v exists iff the approving added vertices have >= n-f sources. *)
(* Conjuncts reordered (cheap ones first). "Nil" comparisons through IsNil (TLC cannot compare "Nil" with a record).  *)
MCRatifyVertexTn(p, v) ==
  /\ IsNil(dag[p][v.round][v.source].ratifiedVertex)
  /\ v \in dag[p][v.round][v.source].vertices
  /\ Cardinality(Sources({u \in AddedVertices(p) : Approves(u, v)})) >= n-f
  /\ \A u \in RatifiableVertices(v) : ~IsNil(dag[p][u.round][u.source].ratifiedVertex)
                                     /\ u = dag[p][u.round][u.source].ratifiedVertex
  /\ dag' = [a \in Proc |-> [x \in Rounds |-> [b \in Proc |->
               IF a = p /\ x = v.round /\ b = v.source
               THEN [vertices |-> dag[a][x][b].vertices,
                     ratifiedVertex |-> v]
               ELSE dag[a][x][b]]]]
  /\ UNCHANGED <<faulty>>
  /\ IF v.round % 5 = 1 /\ v.source = ChooseLeader((v.round \div 5)+1)
     THEN LeaderConsensus!UpdateWaveTn(p,
            (v.round \div 5)+1, RatifiableWaveLeaders(v))
     ELSE UNCHANGED LeaderConsensus!vars

(* Next, with each quantifier moved to the disjunct that reads it. *)
MCNext ==
  \E p \in Proc :
     \/ UNCHANGED <<commitWithRef, decidedWave, leaderReachablity, leaderSeq>>
        /\ ProcessFailureTn(p)
     \/ \E v \in VertexSet : MCKeepAdd(p, v) /\ AddVertexTn(p, v)
     \/ \E v \in VertexSet : MCKeepRatify(p, v) /\ MCRatifyVertexTn(p, v)

MCIsPrefix(s, t) == Len(s) <= Len(t) /\ SubSeq(t, 1, Len(s)) = s
MCLeaderConsistency ==
   \A p, q \in Proc:
    p \notin faultyLC /\ q \notin faultyLC /\ decidedWave[p] <= decidedWave[q] =>
         MCIsPrefix(leaderSeq[p].current, leaderSeq[q].current)
MCLeaderMonotonicity ==
   \A p \in Proc: p \notin faultyLC =>
      MCIsPrefix(leaderSeq[p].last, leaderSeq[p].current)

(* Reachability witnesses: each is expected to be violated on the repaired  *)
(* spec, where a violation shows that the state it excludes is reached.     *)
NoDecision == \A p \in Proc : decidedWave[p] = 0
NoTwoDecide == ~\E p, q \in Proc : p # q /\ p \notin faulty /\ q \notin faulty
                                   /\ decidedWave[p] > 0 /\ decidedWave[q] > 0
NoRatified == \A p \in Proc, x \in Rounds, o \in Proc : IsNil(dag[p][x][o].ratifiedVertex)
NoWaveEnd == \A p \in Proc \ faulty : dag[p][5*w][p].vertices = {}

(* The string "Nil" added to VertexSet: an instance outside VertexSetTypeAs. *)
MCVertexSetNil == MCVertexSet \cup {"Nil"}
NoLeaderAdded == \A p \in Proc : leaderReachablity[p][1].exists = FALSE
=============================================================================
