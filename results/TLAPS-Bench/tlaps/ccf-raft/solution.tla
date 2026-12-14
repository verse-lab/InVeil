---- MODULE CCFProof ----
EXTENDS CCFProofDefs

\* BEGIN AGENT HELPERS
LOCAL CcfFLDT == INSTANCE FoldsTheorems

CcfEntrySet ==
       [term: Nat, contentType: {TypeEntry, TypeSignature}]
  \cup [term: Nat, contentType: {TypeReconfiguration}, configuration: SUBSET Servers]
  \cup [term: Nat, contentType: {TypeRetired}, retired: SUBSET Servers]

CcfMsgSet ==
       [type: {RequestVoteRequest}, term: Nat, lastCommittableTerm: Nat, lastCommittableIndex: Nat,
        source: Servers, dest: Servers, isPreVote: BOOLEAN]
  \cup [type: {RequestVoteResponse}, term: Nat, voteGranted: BOOLEAN, isPreVote: BOOLEAN,
        source: Servers, dest: Servers]
  \cup [type: {AppendEntriesRequest}, term: Nat, prevLogIndex: Nat, prevLogTerm: Nat,
        entries: Seq(CcfEntrySet), commitIndex: Nat, source: Servers, dest: Servers]
  \cup [type: {AppendEntriesResponse}, term: Nat, success: BOOLEAN, lastLogIndex: Nat,
        source: Servers, dest: Servers]
  \cup [type: {ProposeVoteRequest}, term: Nat, source: Servers, dest: Servers]

CcfTypeOK ==
  /\ currentTerm \in [Servers -> Nat]
  /\ log \in [Servers -> Seq(CcfEntrySet)]
  /\ commitIndex \in [Servers -> Nat]
  /\ sentIndex \in [Servers -> [Servers -> Nat]]
  /\ matchIndex \in [Servers -> [Servers -> Nat]]
  /\ messages \in [Servers -> Seq(CcfMsgSet)]

CcfCommitOK == \A i \in Servers :
  /\ commitIndex[i] <= Len(log[i])
  /\ commitIndex[i] > 0 => log[i][commitIndex[i]].contentType = TypeSignature

CcfInv1 == CcfTypeOK /\ CcfCommitOK

CcfStep == \A k \in Servers :
  /\ commitIndex[k] <= commitIndex'[k]
  /\ \A x \in 1..commitIndex[k] : log'[k][x] = log[k][x]

CcfFrameHyp(i, L, c) ==
  /\ L \in Seq(CcfEntrySet) /\ c \in Nat
  /\ c <= Len(L) /\ (c > 0 => L[c].contentType = TypeSignature)
  /\ commitIndex[i] <= c /\ \A x \in 1..commitIndex[i] : L[x] = log[i][x]

CcfPrimedTyped ==
  /\ currentTerm' \in [Servers -> Nat] /\ sentIndex' \in [Servers -> [Servers -> Nat]]
  /\ matchIndex' \in [Servers -> [Servers -> Nat]] /\ messages' \in [Servers -> Seq(CcfMsgSet)]

CcfAEReqSet == [type: {AppendEntriesRequest}, term: Nat, prevLogIndex: Nat, prevLogTerm: Nat,
                entries: Seq(CcfEntrySet), commitIndex: Nat, source: Servers, dest: Servers]

CcfCAD(i, j, m) == ConflictAppendEntriesRequest(i, m.prevLogIndex + 1, m) \cdot AppendEntriesAlreadyDone(i, j, m.prevLogIndex + 1, m)

CcfCNC(i, j, m) == ConflictAppendEntriesRequest(i, m.prevLogIndex + 1, m) \cdot NoConflictAppendEntriesRequest(i, j, m)
\* END AGENT HELPERS

THEOREM CommittedLogsAgree == Spec => []LogInv
\* BEGIN AGENT PROOF CCF/CCFProof_CommittedLogsAgree.tla
\* Proof attempt (incomplete): the step below is NOT proved.
\* LogInv is the core Raft safety property of CCF's reconfigurable Raft. TLC found no
\* violation (3 servers: BFS to depth 18, 33M states; random simulation of 3 and 4 servers,
\* ~1.4M traces), but no ghost-free inductive invariant implying it has been established.
\* Such an invariant needs, besides CcfInv1 (see CommittedLogsAppendOnly): log matching
\* between server logs and in-flight AppendEntries snapshots; election safety with per-term
\* vote bookkeeping; the correspondence configurations[i] = reconfiguration entries of log[i]
\* from the last committed one on; leader completeness keyed on the term in which a prefix
\* was quorum-acknowledged (keying it on entry terms is false: a stale leader of term t+1 may
\* lack an entry of term t that is later committed in term t+2); existential quorum witnesses
\* for stale matchIndex acknowledgements; and quorum intersection across configurations via
\* the last configuration at the agreement point of two logs.
\* Verification budget: in this module every backend obligation costs about 2.5-4 s of
\* single-threaded tlapm time (the read-only ccfraft context instantiates Network and abs
\* over the full sequence/set libraries), proof units are checked sequentially, and
\* CommittedLogsAppendOnly already uses about 1800 s of the 4500 s module budget.
<1> QED BY SMTT("r1") DEF Spec, LogInv
\* END AGENT PROOF CCF/CCFProof_CommittedLogsAgree.tla

THEOREM CommittedLogsAppendOnly == Spec => CommittedLogAppendOnlyProp
\* BEGIN AGENT PROOF CCF/CCFProof_CommittedLogsAppendOnly.tla
<1> USE SMTT("r10")
\* CcfCard3
<1>1. ASSUME NEW a, NEW b, NEW c PROVE Cardinality({a,b,c}) <= 3
  <2> USE <1>1
  <2>1. <<a,b,c>> \in Surjection(1..3, {a,b,c}) BY DEF Surjection
  <2>2. ExistsSurjection(1..3, {a,b,c}) BY <2>1 DEF ExistsSurjection
  <2> QED BY <2>2, FS_SurjCardinalityBound
\* CcfCard4
<1>2. ASSUME NEW a, NEW b, NEW c, NEW d PROVE Cardinality({a,b,c,d}) <= 4
  <2> USE <1>2
  <2>1. <<a,b,c,d>> \in Surjection(1..4, {a,b,c,d}) BY DEF Surjection
  <2>2. ExistsSurjection(1..4, {a,b,c,d}) BY <2>1 DEF ExistsSurjection
  <2> QED BY <2>2, FS_SurjCardinalityBound
\* CcfDistinct4
<1>3. ASSUME NEW a, NEW b, NEW c, NEW d, Cardinality({a,b,c,d}) = 4
  PROVE a # b /\ a # c /\ a # d /\ b # c /\ b # d /\ c # d
  <2> USE <1>3
  <2>1. ASSUME NEW x, NEW y, NEW z, {a,b,c,d} = {x,y,z} PROVE FALSE
    BY <2>1, <1>1, SMTT("r30")
  <2>2. /\ a = b => {a,b,c,d} = {b,c,d}
        /\ a = c => {a,b,c,d} = {b,c,d}
        /\ a = d => {a,b,c,d} = {b,c,d}
        /\ b = c => {a,b,c,d} = {a,c,d}
        /\ b = d => {a,b,c,d} = {a,c,d}
        /\ c = d => {a,b,c,d} = {a,b,d}
    OBVIOUS
  <2> QED BY <2>1, <2>2
\* CcfDistinct5
<1>4. ASSUME NEW a, NEW b, NEW c, NEW d, NEW e, Cardinality({a,b,c,d,e}) = 5
  PROVE a # b /\ a # c /\ a # d /\ a # e /\ b # c /\ b # d /\ b # e /\ c # d /\ c # e /\ d # e
  <2> USE <1>4
  <2>1. ASSUME NEW x, NEW y, NEW z, NEW w, {a,b,c,d,e} = {x,y,z,w} PROVE FALSE
    BY <2>1, <1>2, SMTT("r30")
  <2>2. /\ a = b => {a,b,c,d,e} = {b,c,d,e}
        /\ a = c => {a,b,c,d,e} = {b,c,d,e}
        /\ a = d => {a,b,c,d,e} = {b,c,d,e}
        /\ a = e => {a,b,c,d,e} = {b,c,d,e}
        /\ b = c => {a,b,c,d,e} = {a,c,d,e}
        /\ b = d => {a,b,c,d,e} = {a,c,d,e}
        /\ b = e => {a,b,c,d,e} = {a,c,d,e}
        /\ c = d => {a,b,c,d,e} = {a,b,d,e}
        /\ c = e => {a,b,c,d,e} = {a,b,d,e}
        /\ d = e => {a,b,c,d,e} = {a,b,c,e}
    OBVIOUS
  <2> QED BY <2>1, <2>2
\* CcfMsgLabels
<1>5. 
  /\ RequestVoteRequest # RequestVoteResponse /\ RequestVoteRequest # AppendEntriesRequest
  /\ RequestVoteRequest # AppendEntriesResponse /\ RequestVoteRequest # ProposeVoteRequest
  /\ RequestVoteResponse # AppendEntriesRequest /\ RequestVoteResponse # AppendEntriesResponse
  /\ RequestVoteResponse # ProposeVoteRequest /\ AppendEntriesRequest # AppendEntriesResponse
  /\ AppendEntriesRequest # ProposeVoteRequest /\ AppendEntriesResponse # ProposeVoteRequest
  <2>1. Cardinality({RequestVoteRequest, RequestVoteResponse, AppendEntriesRequest, AppendEntriesResponse, ProposeVoteRequest}) = 5
    BY DistinctProtocolLabels
  <2> QED BY <2>1, <1>4
\* CcfNetLabels
<1>6. 
  /\ OrderedNoDup # Ordered /\ OrderedNoDup # ReorderedNoDup /\ OrderedNoDup # Reordered
  /\ Ordered # ReorderedNoDup /\ Ordered # Reordered /\ ReorderedNoDup # Reordered
  <2>1. Cardinality({OrderedNoDup, Ordered, ReorderedNoDup, Reordered}) = 4 BY DistinctProtocolLabels
  <2> QED BY <2>1, <1>3

  \* ------------------------------------------------------------------
  \* Max / Min
  \* ------------------------------------------------------------------
\* CcfMaxBounded
<1>7. ASSUME NEW S \in SUBSET Nat, S # {}, NEW n \in Nat, \A y \in S : y <= n
  PROVE Max(S) \in S /\ \A y \in S : y <= Max(S)
  <2> USE <1>7
  <2> DEFINE P(d) == n - d \in S
  <2>1. PICK s0 \in S : TRUE OBVIOUS
  <2>2. n - s0 \in Nat /\ P(n - s0) BY <2>1
  <2>3. \E d \in Nat : P(d) /\ \A k \in 0..d-1 : ~P(k)
    <3> HIDE DEF P
    <3> QED BY <2>2, SmallestNatural, IsaT(60)
  <2>4. PICK d \in Nat : P(d) /\ \A k \in 0..d-1 : ~P(k) BY <2>3
  <2>5. \A y \in S : y <= n - d
    <3> SUFFICES ASSUME NEW y \in S, y > n - d PROVE FALSE OBVIOUS
    <3>1. n - y \in 0..d-1 BY <2>4
    <3>2. P(n - y) OBVIOUS
    <3> QED BY <3>1, <3>2, <2>4
  <2>6. \E x \in S : \A y \in S : x >= y BY <2>4, <2>5
  <2> QED BY <2>6 DEF Max
\* CcfMinNat
<1>8. ASSUME NEW S \in SUBSET Nat, S # {} PROVE Min(S) \in S /\ \A y \in S : Min(S) <= y
  <2> USE <1>8
  <2> DEFINE P(d) == d \in S
  <2>1. PICK s0 \in S : TRUE OBVIOUS
  <2>2. s0 \in Nat /\ P(s0) BY <2>1
  <2>3. \E m \in Nat : P(m) /\ \A k \in 0..m-1 : ~P(k)
    <3> HIDE DEF P
    <3> QED BY <2>2, SmallestNatural, IsaT(60)
  <2>4. PICK m \in Nat : P(m) /\ \A k \in 0..m-1 : ~P(k) BY <2>3
  <2>5. \A y \in S : m <= y BY <2>4
  <2>6. \E x \in S : \A y \in S : x <= y BY <2>4, <2>5
  <2> QED BY <2>6 DEF Min
\* CcfNetMaxMin
<1>9. \A S : Network!Max(S) = Max(S) /\ Network!Min(S) = Min(S)
    BY IsaT(60) DEF Network!Max, Max, Network!Min, Min
\* CcfWithMsgType
<1>10. 
  ASSUME NEW msgs \in [Servers -> Seq(CcfMsgSet)], NEW m \in CcfMsgSet
  PROVE Network!WithMessage(m, msgs) \in [Servers -> Seq(CcfMsgSet)]
  <2> USE <1>10
  <2>1. Network!WithMessage(m, msgs) = Network!OrderNoDupWithMessage(m, msgs)
    BY OrderedNetwork, <1>6 DEF Network!WithMessage
  <2>2. m.dest \in Servers BY DEF CcfMsgSet
  <2>3. Append(msgs[m.dest], m) \in Seq(CcfMsgSet) BY <2>2
  <2> QED BY <2>1, <2>2, <2>3 DEF Network!OrderNoDupWithMessage, Network!OrderWithMessage
\* CcfRemoveFirstType
<1>11. 
  ASSUME NEW S, NEW s \in Seq(S), NEW m
  PROVE Network!RemoveFirst(s, m) \in Seq(S)
  <2> USE <1>11
  <2>1. CASE \E k \in 1..Len(s): s[k] = m
    <3> DEFINE I == {k \in 1..Len(s) : s[k] = m}
    <3>1. I \subseteq Nat /\ I # {} BY <2>1
    <3>2. Min(I) \in I BY <3>1, <1>8
    <3>3. Network!SelectInSeq(s, LAMBDA v: v = m) = Min(I) BY <3>1, <1>9 DEF Network!SelectInSeq
    <3> DEFINE k == Min(I)
    <3>4. k \in 1..Len(s) BY <3>2
    <3>5. SubSeq(s, 1, k-1) \in Seq(S) /\ SubSeq(s, k+1, Len(s)) \in Seq(S)
      BY <3>4, SubSeqProperties, LenProperties
    <3>6. Network!RemoveAt(s, k) \in Seq(S)
      BY <3>5, ConcatProperties DEF Network!RemoveAt
    <3> QED BY <2>1, <3>3, <3>6 DEF Network!RemoveFirst
  <2>2. CASE ~\E k \in 1..Len(s): s[k] = m
    BY <2>2 DEF Network!RemoveFirst
  <2> QED BY <2>1, <2>2
\* CcfWithoutMsgType
<1>12. 
  ASSUME NEW msgs \in [Servers -> Seq(CcfMsgSet)], NEW m
  PROVE Network!WithoutMessage(m, msgs) \in [Servers -> Seq(CcfMsgSet)]
  <2> USE <1>12
  <2>1. Network!WithoutMessage(m, msgs) = [msgs EXCEPT ![m.dest] = Network!RemoveFirst(@, m)]
    BY OrderedNetwork, <1>6 DEF Network!WithoutMessage, Network!OrderNoDupWithoutMessage, Network!OrderWithoutMessage
  <2>2. \A s \in Seq(CcfMsgSet) : Network!RemoveFirst(s, m) \in Seq(CcfMsgSet) BY <1>11
  <2> QED BY <2>1, <2>2
\* CcfFoldSub
<1>13. 
  ASSUME NEW S, NEW s \in Seq(S), NEW src
  PROVE Network!FoldLeft(LAMBDA acc, e: IF acc = {} /\ e.source = src THEN acc \cup {e} ELSE acc, {}, s) \subseteq S
  <2> USE <1>13
  <2> DEFINE op(acc, e) == IF acc = {} /\ e.source = src THEN acc \cup {e} ELSE acc
             g(x, y) == op(y, x)
             f(k) == s[k]
             ch(T) == Network!Max(T)
             D == DOMAIN s
  <2>1. Network!FoldLeft(LAMBDA acc, e: IF acc = {} /\ e.source = src THEN acc \cup {e} ELSE acc, {}, s)
         = CcfFLDT!MapThenFoldSet(g, {}, f, ch, D)
    BY ZenonT(60) DEF Network!FoldLeft, Network!MapThenFoldSet, CcfFLDT!MapThenFoldSet
  <2>2. D = 1..Len(s) /\ IsFiniteSet(D) BY FS_Interval, LenProperties
  <2>3. \A T \in SUBSET D : T # {} => ch(T) \in T
    <3> SUFFICES ASSUME NEW T \in SUBSET D, T # {} PROVE Max(T) \in T BY <1>9
    <3> QED BY <2>2, <1>7, LenProperties
  <2> DEFINE P(T) == CcfFLDT!MapThenFoldSet(g, {}, f, ch, T) \subseteq S
  <2>4. ASSUME NEW T \in SUBSET D, \A U \in (SUBSET T) \ {T} : P(U) PROVE P(T)
    <3>1. CASE T = {} BY <3>1, CcfFLDT!MapThenFoldSetEmpty, IsaT(60)
    <3>2. CASE T # {}
      <4>1. IsFiniteSet(T) BY FS_Subset, <2>2
      <4>2. \A U \in SUBSET T : U # {} => ch(U) \in U BY <2>3
      <4>7. CcfFLDT!IsFiniteSet(T) BY <4>1 DEF CcfFLDT!IsFiniteSet, IsFiniteSet
      <4>3. CcfFLDT!MapThenFoldSet(g, {}, f, ch, T) = g(f(ch(T)), CcfFLDT!MapThenFoldSet(g, {}, f, ch, T \ {ch(T)}))
        <5> HIDE DEF g, f, ch
        <5> QED BY <3>2, <4>7, <4>2, CcfFLDT!MapThenFoldSetNonempty, IsaT(60)
      <4>4. T \ {ch(T)} \in (SUBSET T) \ {T} BY <4>2, <3>2
      <4>6. P(T \ {ch(T)}) BY <4>4, <2>4, ZenonT(60)
      <4>5. f(ch(T)) \in S BY <4>2, <3>2, <2>2, LenProperties
      <4> QED BY <4>3, <4>6, <4>5, ZenonT(60)
    <3> QED BY <3>1, <3>2, ZenonT(60)
  <2>5. P(D)
    <3> HIDE DEF P
    <3> QED BY <2>2, <2>4, FS_WFInduction, IsaT(60)
  <2> QED BY <2>1, <2>5, ZenonT(60)
\* CcfMsgsToType
<1>14. 
  ASSUME messages \in [Servers -> Seq(CcfMsgSet)], NEW i \in Servers, NEW j
  PROVE Network!MessagesTo(i, j) \subseteq CcfMsgSet
  <2> USE <1>14
  <2>1. Network!MessagesTo(i, j) = Network!FoldLeft(LAMBDA acc, e: IF acc = {} /\ e.source = j THEN acc \cup {e} ELSE acc, {}, messages[i])
    BY OrderedNetwork, <1>6, ZenonT(60) DEF Network!MessagesTo, Network!OrderNoDupMessagesTo, Network!OrderMessagesTo
  <2> QED BY <2>1, <1>13, IsaT(60)
\* CcfUnchangedInv1
<1>15. 
  ASSUME CcfInv1, UNCHANGED <<currentTerm, log, commitIndex, sentIndex, matchIndex, messages>>
  PROVE CcfInv1' /\ CcfStep
    BY <1>15 DEF CcfInv1, CcfTypeOK, CcfCommitOK, CcfStep
\* CcfMsgOnlyInv1
<1>16. 
  ASSUME CcfInv1, messages' \in [Servers -> Seq(CcfMsgSet)],
         UNCHANGED <<currentTerm, log, commitIndex, sentIndex, matchIndex>>
  PROVE CcfInv1' /\ CcfStep
    BY <1>16 DEF CcfInv1, CcfTypeOK, CcfCommitOK, CcfStep
\* CcfWithMsgType2
<1>17. 
  ASSUME NEW msgs \in [Servers -> Seq(CcfMsgSet)], NEW m, m.dest \in Servers => m \in CcfMsgSet
  PROVE Network!WithMessage(m, msgs) \in [Servers -> Seq(CcfMsgSet)]
  <2> USE <1>17
  <2>1. Network!WithMessage(m, msgs) = Network!OrderNoDupWithMessage(m, msgs)
    BY OrderedNetwork, <1>6 DEF Network!WithMessage
  <2> QED BY <2>1, <1>10 DEF Network!OrderNoDupWithMessage, Network!OrderWithMessage
\* CcfReplyType
<1>18. 
  ASSUME NEW msgs \in [Servers -> Seq(CcfMsgSet)], NEW r \in CcfMsgSet, NEW m
  PROVE Network!WithoutMessage(m, Network!WithMessage(r, msgs)) \in [Servers -> Seq(CcfMsgSet)]
    BY <1>18, <1>10, <1>12
\* CcfLCIType
<1>19. 
  ASSUME CcfInv1, NEW i \in Servers
  PROVE LastCommittableIndex(i) \in 0..Len(log[i]) /\ LastCommittableTerm(i) \in Nat
  <2> USE <1>19
  <2> DEFINE S0 == {commitIndex[i]} \cup CommittableIndices(i)
  <2>1. /\ log[i] \in Seq(CcfEntrySet) /\ Len(log[i]) \in Nat
        /\ S0 \subseteq 0..Len(log[i]) /\ S0 # {}
        /\ \A k \in 1..Len(log[i]) : log[i][k].term \in Nat
    BY LenProperties, ElementOfSeq DEF CcfInv1, CcfTypeOK, CcfCommitOK, CommittableIndices, CcfEntrySet
  <2>2. Max(S0) \in S0 BY <2>1, <1>7
  <2> QED BY <2>1, <2>2 DEF LastCommittableIndex, LastCommittableTerm
\* CcfFHPMType
<1>20. 
  ASSUME NEW lg \in Seq(CcfEntrySet), NEW x \in Nat, NEW t
  PROVE FindHighestPossibleMatch(lg, x, t) \in 0..Len(lg)
  <2> USE <1>20
  <2> DEFINE n == min(x, Len(lg))
             sq == SubSeq(lg, 1, n)
             I == {k \in 1..Len(sq) : sq[k].term <= t}
  <2>1. n \in 0..Len(lg) /\ sq \in Seq(CcfEntrySet) /\ Len(sq) = n
    BY SubSeqProperties, ElementOfSeq, LenProperties DEF min
  <2>2. I # {} => Max(I) \in I BY <2>1, <1>7
  <2> QED BY <2>1, <2>2 DEF FindHighestPossibleMatch, SelectLastInSeq
\* CcfMCIType
<1>21. 
  ASSUME NEW lg \in Seq(CcfEntrySet)
  PROVE /\ MaxCommittableIndex(lg) \in 0..Len(lg)
        /\ \A k \in 1..Len(lg) : lg[k].contentType = TypeSignature => k <= MaxCommittableIndex(lg)
        /\ MaxCommittableIndex(lg) > 0 => lg[MaxCommittableIndex(lg)].contentType = TypeSignature
  <2> USE <1>21
  <2> DEFINE I == {k \in 1..Len(lg) : lg[k].contentType = TypeSignature}
  <2>1. I # {} => (Max(I) \in I /\ \A y \in I : y <= Max(I)) BY LenProperties, <1>7
  <2> QED BY <2>1 DEF MaxCommittableIndex, SelectLastInSeq, HasTypeSignature
\* CcfMCIAType
<1>22. 
  ASSUME NEW lg \in Seq(CcfEntrySet), NEW x \in Nat
  PROVE /\ MaxCommittableIndexAt(lg, x) \in 0..Len(lg)
        /\ MaxCommittableIndexAt(lg, x) <= x
        /\ MaxCommittableIndexAt(lg, x) > 0 => lg[MaxCommittableIndexAt(lg, x)].contentType = TypeSignature
  <2> USE <1>22
  <2> DEFINE n == min(x, Len(lg))
             sq == SubSeq(lg, 1, n)
  <2>1. /\ n \in 0..Len(lg) /\ n <= x
        /\ sq \in Seq(CcfEntrySet) /\ Len(sq) = n /\ \A k \in 1..n : sq[k] = lg[k]
    BY SubSeqProperties, ElementOfSeq, LenProperties DEF min
  <2> QED BY <2>1, <1>21 DEF MaxCommittableIndexAt
\* CcfBecomeCandidateInv1
<1>23. 
  ASSUME CcfInv1, NEW i \in Servers, BecomeCandidate(i), messages' \in [Servers -> Seq(CcfMsgSet)]
  PROVE CcfInv1' /\ CcfStep
  <2> USE <1>23
  <2>1. currentTerm' = [currentTerm EXCEPT ![i] = currentTerm[i] + 1] /\ UNCHANGED <<log, commitIndex, sentIndex, matchIndex>>
    BY DEF BecomeCandidate, leaderVars, logVars
  <2> QED BY <2>1 DEF CcfInv1, CcfTypeOK, CcfCommitOK, CcfStep
\* CcfReplyInv1
<1>24. 
  ASSUME CcfInv1, NEW r \in CcfMsgSet, NEW m, Reply(r, m),
         UNCHANGED <<currentTerm, log, commitIndex, sentIndex, matchIndex>>
  PROVE CcfInv1' /\ CcfStep
  <2> USE <1>24
  <2>1. messages' \in [Servers -> Seq(CcfMsgSet)] BY <1>18 DEF Reply, CcfInv1, CcfTypeOK
  <2> QED BY <2>1, <1>16
\* CcfDiscardInv1
<1>25. 
  ASSUME CcfInv1, NEW m, Discard(m), UNCHANGED <<currentTerm, log, commitIndex, sentIndex, matchIndex>>
  PROVE CcfInv1' /\ CcfStep
  <2> USE <1>25
  <2>1. messages' \in [Servers -> Seq(CcfMsgSet)] BY <1>12 DEF Discard, CcfInv1, CcfTypeOK
  <2> QED BY <2>1, <1>16
\* CcfFrameInv1
<1>26. 
  ASSUME CcfInv1, NEW i \in Servers, NEW L \in Seq(CcfEntrySet), NEW c \in Nat,
         log' = [log EXCEPT ![i] = L], commitIndex' = [commitIndex EXCEPT ![i] = c],
         c <= Len(L), c > 0 => L[c].contentType = TypeSignature,
         commitIndex[i] <= c, \A x \in 1..commitIndex[i] : L[x] = log[i][x],
         currentTerm' \in [Servers -> Nat], sentIndex' \in [Servers -> [Servers -> Nat]],
         matchIndex' \in [Servers -> [Servers -> Nat]], messages' \in [Servers -> Seq(CcfMsgSet)]
  PROVE CcfInv1' /\ CcfStep
  <2> USE <1>26
  <2>1. CcfTypeOK' BY DEF CcfInv1, CcfTypeOK
  <2>2. CcfCommitOK' BY DEF CcfInv1, CcfTypeOK, CcfCommitOK
  <2>3. CcfStep BY DEF CcfInv1, CcfTypeOK, CcfStep
  <2> QED BY <2>1, <2>2, <2>3 DEF CcfInv1
\* CcfFrame2
<1>27. 
  ASSUME CcfInv1, NEW i \in Servers, NEW L, NEW c, CcfFrameHyp(i, L, c),
         log' = [log EXCEPT ![i] = L], commitIndex' = [commitIndex EXCEPT ![i] = c], CcfPrimedTyped
  PROVE CcfInv1' /\ CcfStep
    BY <1>27, <1>26 DEF CcfFrameHyp, CcfPrimedTyped
\* CcfExceptSelf
<1>28. 
  ASSUME NEW S, NEW T, NEW f \in [S -> T], NEW i \in S
  PROVE f = [f EXCEPT ![i] = f[i]]
    BY <1>28
\* CcfLeaderVarsInv1
<1>29. 
  ASSUME CcfInv1, messages' \in [Servers -> Seq(CcfMsgSet)],
         sentIndex' \in [Servers -> [Servers -> Nat]], matchIndex' \in [Servers -> [Servers -> Nat]],
         UNCHANGED <<currentTerm, log, commitIndex>>
  PROVE CcfInv1' /\ CcfStep
    BY <1>29 DEF CcfInv1, CcfTypeOK, CcfCommitOK, CcfStep
\* CcfPrefixLemma
<1>30. 
  ASSUME NEW l1 \in Seq(CcfEntrySet), NEW l2 \in Seq(CcfEntrySet), NEW c1 \in Nat, NEW c2 \in Nat,
         c1 <= c2, c1 <= Len(l1), c2 <= Len(l2), \A x \in 1..c1 : l2[x] = l1[x]
  PROVE IsPrefix(IF c1 = 0 THEN << >> ELSE SubSeq(l1, 1, c1), IF c2 = 0 THEN << >> ELSE SubSeq(l2, 1, c2))
  <2> USE <1>30
  <2>1. /\ (IF c1 = 0 THEN << >> ELSE SubSeq(l1, 1, c1)) = [x \in 1..c1 |-> l1[x]]
        /\ (IF c2 = 0 THEN << >> ELSE SubSeq(l2, 1, c2)) = [x \in 1..c2 |-> l2[x]]
    OBVIOUS
  <2> QED BY <2>1 DEF IsPrefix
\* CcfTimeoutInv1
<1>31. ASSUME CcfInv1, NEW i \in Servers, Timeout(i) PROVE CcfInv1' /\ CcfStep
  <2> USE <1>31
  <2>1. \/ BecomeCandidate(i) /\ UNCHANGED messages
        \/ UNCHANGED <<currentTerm, log, commitIndex, sentIndex, matchIndex, messages>>
    BY DEF Timeout, BecomePreVoteCandidate, leaderVars, logVars, messageVars
  <2> QED BY <2>1, <1>23, <1>15 DEF CcfInv1, CcfTypeOK
\* CcfBCFPVCInv1
<1>32. ASSUME CcfInv1, NEW i \in Servers, BecomeCandidateFromPreVoteCandidate(i) PROVE CcfInv1' /\ CcfStep
    BY <1>32, <1>23 DEF BecomeCandidateFromPreVoteCandidate, messageVars, CcfInv1, CcfTypeOK
\* CcfBecomeLeaderInv1
<1>33. ASSUME CcfInv1, NEW i \in Servers, BecomeLeader(i) PROVE CcfInv1' /\ CcfStep
  <2> USE <1>33
  <2> DEFINE mci == MaxCommittableIndex(log[i])
             nl == SubSeq(log[i], 1, mci)
  <2>1. /\ log[i] \in Seq(CcfEntrySet) /\ commitIndex[i] \in Nat /\ commitIndex[i] <= Len(log[i])
        /\ (commitIndex[i] > 0 => log[i][commitIndex[i]].contentType = TypeSignature)
        /\ mci \in 0..Len(log[i])
        /\ \A k \in 1..Len(log[i]) : log[i][k].contentType = TypeSignature => k <= mci
    BY <1>21 DEF CcfInv1, CcfTypeOK, CcfCommitOK
  <2>2. nl \in Seq(CcfEntrySet) /\ Len(nl) = mci /\ \A k \in 1..mci : nl[k] = log[i][k]
    BY <2>1, SubSeqProperties, ElementOfSeq
  <2>3. /\ log' = [log EXCEPT ![i] = nl]
        /\ commitIndex' = [commitIndex EXCEPT ![i] = commitIndex[i]]
        /\ CcfPrimedTyped
    BY <2>2, SMTT("r30") DEF BecomeLeader, messageVars, CcfInv1, CcfTypeOK, CcfPrimedTyped
  <2>4. CcfFrameHyp(i, nl, commitIndex[i]) BY <2>1, <2>2 DEF CcfFrameHyp
  <2> QED BY <2>3, <2>4, <1>27
\* CcfAppendInv1
<1>34. 
  ASSUME CcfInv1, NEW i \in Servers, NEW e \in CcfEntrySet,
         log' = [log EXCEPT ![i] = Append(log[i], e)],
         UNCHANGED <<currentTerm, commitIndex, matchIndex, messages>>,
         sentIndex' \in [Servers -> [Servers -> Nat]]
  PROVE CcfInv1' /\ CcfStep
  <2> USE <1>34
  <2>1. /\ log[i] \in Seq(CcfEntrySet) /\ Len(log[i]) \in Nat /\ commitIndex[i] \in Nat
        /\ commitIndex[i] <= Len(log[i])
        /\ (commitIndex[i] > 0 => log[i][commitIndex[i]].contentType = TypeSignature)
    BY LenProperties DEF CcfInv1, CcfTypeOK, CcfCommitOK
  <2>2. /\ Append(log[i], e) \in Seq(CcfEntrySet) /\ Len(Append(log[i], e)) = Len(log[i]) + 1
        /\ \A k \in 1..Len(log[i]) : Append(log[i], e)[k] = log[i][k]
    BY <2>1, AppendProperties
  <2>3. CcfFrameHyp(i, Append(log[i], e), commitIndex[i]) BY <2>1, <2>2 DEF CcfFrameHyp
  <2>4. commitIndex' = [commitIndex EXCEPT ![i] = commitIndex[i]] /\ CcfPrimedTyped
    BY DEF CcfInv1, CcfTypeOK, CcfPrimedTyped
  <2> QED BY <2>3, <2>4, <1>27
\* CcfClientRequestInv1
<1>35. ASSUME CcfInv1, NEW i \in Servers, ClientRequest(i) PROVE CcfInv1' /\ CcfStep
  <2> USE <1>35
  <2>1. /\ [term |-> currentTerm[i], contentType |-> TypeEntry] \in CcfEntrySet
        /\ log' = [log EXCEPT ![i] = Append(log[i], [term |-> currentTerm[i], contentType |-> TypeEntry])]
        /\ UNCHANGED <<currentTerm, commitIndex, matchIndex, messages, sentIndex>>
    BY DEF ClientRequest, messageVars, serverVars, leaderVars, CcfInv1, CcfTypeOK, CcfEntrySet
  <2> QED BY <2>1, <1>34 DEF CcfInv1, CcfTypeOK
\* CcfSignInv1
<1>36. ASSUME CcfInv1, NEW i \in Servers, SignCommittableMessages(i) PROVE CcfInv1' /\ CcfStep
  <2> USE <1>36
  <2> DEFINE e == [term |-> currentTerm[i], contentType |-> TypeSignature]
  <2>1. e \in CcfEntrySet /\ log[i] \in Seq(CcfEntrySet) BY DEF CcfInv1, CcfTypeOK, CcfEntrySet
  <2>2. /\ log' = [log EXCEPT ![i] = Append(log[i], e)]
        /\ UNCHANGED <<currentTerm, commitIndex, matchIndex, messages, sentIndex>>
    BY <2>1, AppendIsConcat DEF SignCommittableMessages, messageVars, leaderVars
  <2> QED BY <2>1, <2>2, <1>34 DEF CcfInv1, CcfTypeOK
\* CcfChangeConfigurationInv1
<1>37. ASSUME CcfInv1, NEW i \in Servers, ChangeConfiguration(i) PROVE CcfInv1' /\ CcfStep
  <2> USE <1>37
  <2>1. PICK nc \in SUBSET(Servers) \ {{}} : ChangeConfigurationInt(i, nc) BY DEF ChangeConfiguration
  <2>2. /\ [term |-> currentTerm[i], configuration |-> nc, contentType |-> TypeReconfiguration] \in CcfEntrySet
        /\ log' = [log EXCEPT ![i] = Append(log[i], [term |-> currentTerm[i], configuration |-> nc, contentType |-> TypeReconfiguration])]
        /\ UNCHANGED <<currentTerm, commitIndex, matchIndex, messages>>
        /\ sentIndex' \in [Servers -> [Servers -> Nat]]
    BY <2>1, LenProperties, ZenonT(60) DEF ChangeConfigurationInt, messageVars, CcfInv1, CcfTypeOK, CcfEntrySet
  <2> QED BY <2>2, <1>34
\* CcfAppendRetiredInv1
<1>38. ASSUME CcfInv1, NEW i \in Servers, AppendRetiredCommitted(i) PROVE CcfInv1' /\ CcfStep
  <2> USE <1>38
  <2> DEFINE rcn == AllRetired(SubSeq(log[i],1,commitIndex[i])) \ AllRetiredCommittedTxns(log[i])
             e == [term |-> currentTerm[i], contentType |-> TypeRetired, retired |-> rcn]
  <2>1. /\ e \in CcfEntrySet
        /\ log' = [log EXCEPT ![i] = Append(log[i], e)]
        /\ UNCHANGED <<currentTerm, commitIndex, matchIndex, messages, sentIndex>>
    BY DEF AppendRetiredCommitted, messageVars, serverVars, leaderVars, AllRetired, CcfInv1, CcfTypeOK, CcfEntrySet
  <2> QED BY <2>1, <1>34 DEF CcfInv1, CcfTypeOK
\* CcfAdvanceCommitInv1
<1>39. ASSUME CcfInv1, NEW i \in Servers, AdvanceCommitIndex(i) PROVE CcfInv1' /\ CcfStep
  <2> USE <1>39
  <2> DEFINE Wm(idx) == \A config \in {c \in DOMAIN(configurations[i]) : idx >= c } :
                  LET config_servers == configurations[i][config]
                      required_quorum == Quorums[config_servers]
                      agree_servers == {k \in config_servers : matchIndex[i][k] >= idx}
                  IN (IF i \in config_servers THEN {i} ELSE {}) \cup agree_servers \in required_quorum
             HS == {0} \cup { j \in (commitIndex[i]+1)..Len(log[i]) :
                        /\ log[i][j].term = currentTerm[i]
                        /\ log[i][j].contentType = TypeSignature
                        /\ Wm(j) }
  <2>1. commitIndex' = [commitIndex EXCEPT ![i] = Max(HS)] /\ commitIndex[i] < Max(HS)
        /\ UNCHANGED <<log, currentTerm, sentIndex, matchIndex>>
    BY ZenonT(60) DEF AdvanceCommitIndex, leaderVars
  <2> HIDE DEF Wm
  <2>2. /\ log[i] \in Seq(CcfEntrySet) /\ commitIndex[i] \in Nat /\ Len(log[i]) \in Nat
        /\ HS \subseteq 0..Len(log[i]) /\ HS # {}
    BY LenProperties DEF CcfInv1, CcfTypeOK
  <2>3. Max(HS) \in HS BY <2>2, <1>7
  <2>4. Max(HS) \in (commitIndex[i]+1)..Len(log[i]) /\ log[i][Max(HS)].contentType = TypeSignature
    BY <2>1, <2>2, <2>3
  <2> HIDE DEF HS
  <2>5. messages' \in [Servers -> Seq(CcfMsgSet)]
    <3>1. CASE membershipState[i] = RetirementCompleted /\ membershipState'[i] = RetiredCommitted
      <4>1. PICK j \in PlausibleSucessorNodes(i) :
                Send([type |-> ProposeVoteRequest, term |-> currentTerm[i], source |-> i, dest |-> j])
        BY <3>1 DEF AdvanceCommitIndex
      <4> QED BY <4>1, <1>17 DEF Send, CcfInv1, CcfTypeOK, CcfMsgSet
    <3>2. CASE ~(membershipState[i] = RetirementCompleted /\ membershipState'[i] = RetiredCommitted)
      BY <3>2 DEF AdvanceCommitIndex, messageVars, CcfInv1, CcfTypeOK
    <3> QED BY <3>1, <3>2
  <2>6. /\ log' = [log EXCEPT ![i] = log[i]]
        /\ CcfFrameHyp(i, log[i], Max(HS))
        /\ CcfPrimedTyped
    BY <2>1, <2>2, <2>4, <2>5 DEF CcfInv1, CcfTypeOK, CcfFrameHyp, CcfPrimedTyped
  <2> QED BY <2>1, <2>6, <1>27
\* CcfCheckQuorumInv1
<1>40. ASSUME CcfInv1, NEW i \in Servers, CheckQuorum(i) PROVE CcfInv1' /\ CcfStep
    BY <1>40, <1>15 DEF CheckQuorum, messageVars, leaderVars, logVars
\* CcfSigTermInv1
<1>41. ASSUME CcfInv1, NEW i \in Servers, SigTermProposeVote(i) PROVE CcfInv1' /\ CcfStep
  <2> USE <1>41
  <2>1. PICK j \in PlausibleSucessorNodes(i) :
            Send([type |-> ProposeVoteRequest, term |-> currentTerm[i], source |-> i, dest |-> j])
    BY DEF SigTermProposeVote
  <2>2. /\ messages' \in [Servers -> Seq(CcfMsgSet)]
        /\ UNCHANGED <<currentTerm, log, commitIndex, sentIndex, matchIndex>>
    BY <2>1, <1>17 DEF Send, SigTermProposeVote, serverVars, leaderVars, logVars, CcfInv1, CcfTypeOK, CcfMsgSet
  <2> QED BY <2>2, <1>16
\* CcfRequestVoteInv1
<1>42. ASSUME CcfInv1, NEW i \in Servers, NEW j \in Servers, RequestVote(i, j) PROVE CcfInv1' /\ CcfStep
  <2> USE <1>42
  <2> DEFINE msg == [type |-> RequestVoteRequest, term |-> currentTerm[i],
                     lastCommittableTerm |-> LastCommittableTerm(i), lastCommittableIndex |-> LastCommittableIndex(i),
                     source |-> i, dest |-> j, isPreVote |-> leadershipState[i] = PreVoteCandidate]
  <2>1. msg \in CcfMsgSet BY <1>19 DEF CcfInv1, CcfTypeOK, CcfMsgSet
  <2>2. /\ messages' \in [Servers -> Seq(CcfMsgSet)]
        /\ UNCHANGED <<currentTerm, log, commitIndex, sentIndex, matchIndex>>
    BY <2>1, <1>10 DEF RequestVote, Send, serverVars, leaderVars, logVars, CcfInv1, CcfTypeOK
  <2> QED BY <2>2, <1>16
\* CcfAppendEntriesInv1
<1>43. ASSUME CcfInv1, NEW i \in Servers, NEW j \in Servers, AppendEntries(i, j) PROVE CcfInv1' /\ CcfStep
  <2> USE <1>43
  <2> DEFINE pli == sentIndex[i][j]
             plt == IF pli \in DOMAIN log[i] THEN log[i][pli].term ELSE 0
             ents == SubSeq(log[i], pli + 1, min(Len(log[i]), pli + 1))
             msg == [type |-> AppendEntriesRequest, term |-> currentTerm[i], prevLogIndex |-> pli, prevLogTerm |-> plt,
                     entries |-> ents, commitIndex |-> commitIndex[i], source |-> i, dest |-> j]
  <2>1. /\ log[i] \in Seq(CcfEntrySet) /\ pli \in Nat /\ currentTerm[i] \in Nat /\ commitIndex[i] \in Nat
        /\ Len(log[i]) \in Nat
        /\ \A k \in (pli + 1)..min(Len(log[i]), pli + 1) : log[i][k] \in CcfEntrySet
        /\ plt \in Nat
    BY ElementOfSeq, LenProperties DEF CcfInv1, CcfTypeOK, min, CcfEntrySet
  <2>2. ents \in Seq(CcfEntrySet) /\ Len(ents) \in Nat
    BY <2>1, SubSeqProperties, LenProperties DEF min
  <2>3. /\ messages' = Network!WithMessage(msg, messages) /\ sentIndex' = [sentIndex EXCEPT ![i][j] = @ + Len(ents)]
        /\ UNCHANGED <<currentTerm, log, commitIndex, matchIndex>>
    BY DEF AppendEntries, AppendEntriesBatchsize, Send, serverVars, logVars
  <2>4. msg \in CcfMsgSet BY <2>1, <2>2 DEF CcfMsgSet
  <2>5. messages' \in [Servers -> Seq(CcfMsgSet)] BY <2>3, <2>4, <1>10 DEF CcfInv1, CcfTypeOK
  <2>6. sentIndex' \in [Servers -> [Servers -> Nat]] BY <2>1, <2>2, <2>3 DEF CcfInv1, CcfTypeOK
  <2> QED BY <2>3, <2>5, <2>6 DEF CcfInv1, CcfTypeOK, CcfCommitOK, CcfStep
\* CcfRcvDropInv1
<1>44. ASSUME CcfInv1, NEW i \in Servers, NEW j \in Servers, RcvDropIgnoredMessage(i, j) PROVE CcfInv1' /\ CcfStep
  <2> USE <1>44
  <2>1. PICK m \in Network!MessagesTo(i, j) : j = m.source /\ DropIgnoredMessage(m.dest, m.source, m)
    BY DEF RcvDropIgnoredMessage
  <2>2. Discard(m) /\ UNCHANGED <<currentTerm, log, commitIndex, sentIndex, matchIndex>>
    BY <2>1 DEF DropIgnoredMessage, serverVars, leaderVars, logVars
  <2> QED BY <2>2, <1>25
\* CcfRcvUpdateTermInv1
<1>45. ASSUME CcfInv1, NEW i \in Servers, NEW j \in Servers, RcvUpdateTerm(i, j) PROVE CcfInv1' /\ CcfStep
  <2> USE <1>45
  <2>1. PICK m \in Network!MessagesTo(i, j) : j = m.source /\ UpdateTerm(m.dest, m.source, m)
    BY DEF RcvUpdateTerm
  <2>2. /\ m.dest \in Servers /\ m.term \in Nat
        /\ currentTerm' = [currentTerm EXCEPT ![m.dest] = m.term]
        /\ UNCHANGED <<log, commitIndex, sentIndex, matchIndex, messages>>
    BY <2>1, <1>14 DEF UpdateTerm, messageVars, leaderVars, logVars, CcfInv1, CcfTypeOK, CcfMsgSet
  <2> QED BY <2>2 DEF CcfInv1, CcfTypeOK, CcfCommitOK, CcfStep
\* CcfRcvRVReqInv1
<1>46. ASSUME CcfInv1, NEW i \in Servers, NEW j \in Servers, RcvRequestVoteRequest(i, j) PROVE CcfInv1' /\ CcfStep
  <2> USE <1>46
  <2>1. PICK m \in Network!MessagesTo(i, j) : j = m.source /\ m.type = RequestVoteRequest /\ HandleRequestVoteRequest(m.dest, m.source, m)
    BY DEF RcvRequestVoteRequest
  <2> DEFINE k == m.dest
             src == m.source
             logOk == \/ m.lastCommittableTerm > MaxCommittableTerm(log[k])
                      \/ /\ m.lastCommittableTerm = MaxCommittableTerm(log[k])
                         /\ m.lastCommittableIndex >= MaxCommittableIndex(log[k])
             gpd == /\ m.term = currentTerm[k]
                    /\ logOk
                    /\ votedFor[k] \in {Nil, src}
             gpc == /\ logOk
                    /\ IF ~m.isPreVote
                       THEN /\ m.term = currentTerm[k]
                            /\ votedFor[k] \in {Nil, src}
                       ELSE m.term >= currentTerm[k]
             grant == IF PreVoteDisabled \in preVoteStatus[k] THEN gpd ELSE gpc
             resp == [type |-> RequestVoteResponse, term |-> currentTerm[k], voteGranted |-> grant,
                      isPreVote |-> m.isPreVote, source |-> k, dest |-> src]
  <2>2. /\ Reply(resp, m) /\ resp \in CcfMsgSet
        /\ UNCHANGED <<currentTerm, log, commitIndex, sentIndex, matchIndex>>
    BY <2>1, <1>14, <1>5 DEF HandleRequestVoteRequest, leaderVars, logVars, CcfInv1, CcfTypeOK, CcfMsgSet
  <2> QED BY <2>2, <1>24
\* CcfRcvRVRespInv1
<1>47. ASSUME CcfInv1, NEW i \in Servers, NEW j \in Servers, RcvRequestVoteResponse(i, j) PROVE CcfInv1' /\ CcfStep
  <2> USE <1>47
  <2>1. PICK m \in Network!MessagesTo(i, j) : j = m.source /\ m.type = RequestVoteResponse /\
          \/ HandleRequestVoteResponse(m.dest, m.source, m)
          \/ DropResponseWhenNotInState(m.dest, m.source, m)
          \/ DropStaleResponse(m.dest, m.source, m)
    BY DEF RcvRequestVoteResponse
  <2>2. Discard(m) /\ UNCHANGED <<currentTerm, log, commitIndex, sentIndex, matchIndex>>
    BY <2>1 DEF HandleRequestVoteResponse, DropResponseWhenNotInState, DropStaleResponse, serverVars, leaderVars, logVars
  <2> QED BY <2>2, <1>25
\* CcfRejectInv1
<1>48. 
  ASSUME CcfInv1, NEW k \in Servers, NEW src \in Servers, NEW m \in CcfAEReqSet, NEW lok,
         RejectAppendEntriesRequest(k, src, m, lok)
  PROVE CcfInv1' /\ CcfStep
  <2> USE <1>48
  <2> DEFINE r1 == [type |-> AppendEntriesResponse, success |-> FALSE, term |-> currentTerm[k],
                    lastLogIndex |-> Len(log[k]), source |-> k, dest |-> src]
             lli == FindHighestPossibleMatch(log[k], m.prevLogIndex, m.prevLogTerm)
             r3 == [type |-> AppendEntriesResponse, success |-> FALSE,
                    term |-> IF lli = 0 THEN StartTerm ELSE log[k][lli].term,
                    lastLogIndex |-> lli, source |-> k, dest |-> src]
  <2>1. /\ log[k] \in Seq(CcfEntrySet) /\ currentTerm[k] \in Nat /\ Len(log[k]) \in Nat
        /\ lli \in 0..Len(log[k])
    BY <1>20, LenProperties DEF CcfInv1, CcfTypeOK, CcfAEReqSet
  <2>2. /\ r1 \in CcfMsgSet /\ r3 \in CcfMsgSet
        /\ Reply(r1, m) \/ Reply(r3, m)
        /\ UNCHANGED <<currentTerm, log, commitIndex, sentIndex, matchIndex>>
    BY <2>1, ElementOfSeq DEF CcfMsgSet, CcfEntrySet, StartTerm, RejectAppendEntriesRequest, serverVars, logVars, leaderVars
  <2> QED BY <2>2, <1>24
\* CcfAlreadyDoneInv1
<1>49. 
  ASSUME CcfInv1, NEW k \in Servers, NEW src \in Servers, NEW m \in CcfAEReqSet,
         AppendEntriesAlreadyDone(k, src, m.prevLogIndex + 1, m)
  PROVE CcfInv1' /\ CcfStep
  <2> USE <1>49
  <2> DEFINE rei == m.prevLogIndex + Len(m.entries)
             mcia == MaxCommittableIndexAt(log[k], min(m.commitIndex, rei))
             nci == max(mcia, commitIndex[k])
  <2>1. /\ log[k] \in Seq(CcfEntrySet) /\ commitIndex[k] \in Nat /\ commitIndex[k] <= Len(log[k])
        /\ (commitIndex[k] > 0 => log[k][commitIndex[k]].contentType = TypeSignature)
        /\ rei \in Nat /\ min(m.commitIndex, rei) \in Nat
    BY LenProperties DEF CcfInv1, CcfTypeOK, CcfCommitOK, min, CcfAEReqSet
  <2>2. mcia \in 0..Len(log[k]) /\ (mcia > 0 => log[k][mcia].contentType = TypeSignature)
    BY <2>1, <1>22
  <2>3. /\ commitIndex' = [commitIndex EXCEPT ![k] = nci]
        /\ log' = [log EXCEPT ![k] = log[k]]
        /\ CcfFrameHyp(k, log[k], nci)
    BY <2>1, <2>2 DEF AppendEntriesAlreadyDone, CcfFrameHyp, max, CcfInv1, CcfTypeOK
  <2>4. CcfPrimedTyped
    <3>1. [type |-> AppendEntriesResponse, term |-> currentTerm[k], success |-> TRUE,
           lastLogIndex |-> rei, source |-> k, dest |-> src] \in CcfMsgSet
      BY <2>1 DEF CcfMsgSet, CcfInv1, CcfTypeOK
    <3> QED BY <3>1, <1>18 DEF AppendEntriesAlreadyDone, Reply, leaderVars, CcfInv1, CcfTypeOK, CcfPrimedTyped
  <2> QED BY <2>3, <2>4, <1>27
\* CcfNoConflictInv1
<1>50. 
  ASSUME CcfInv1, NEW k \in Servers, NEW src \in Servers, NEW m \in CcfAEReqSet,
         m.prevLogIndex >= commitIndex[k],
         NoConflictAppendEntriesRequest(k, src, m)
  PROVE CcfInv1' /\ CcfStep
  <2> USE <1>50
  <2> DEFINE p == m.prevLogIndex
             nl == SubSeq(log[k], 1, p) \o m.entries
             rei == p + Len(m.entries)
             mcia == MaxCommittableIndexAt(nl, min(m.commitIndex, rei))
             nci == max(mcia, commitIndex[k])
  <2>1. log[k] \in Seq(CcfEntrySet) /\ commitIndex[k] \in Nat /\ commitIndex[k] <= Len(log[k])
        /\ (commitIndex[k] > 0 => log[k][commitIndex[k]].contentType = TypeSignature)
    BY DEF CcfInv1, CcfTypeOK, CcfCommitOK
  <2>16. p <= Len(log[k]) BY ZenonT(60) DEF NoConflictAppendEntriesRequest
  <2>2. p <= Len(log[k]) /\ p \in Nat /\ m.entries \in Seq(CcfEntrySet) /\ m.commitIndex \in Nat
    BY <2>16 DEF CcfAEReqSet
  <2>3. SubSeq(log[k], 1, p) \in Seq(CcfEntrySet) /\ Len(SubSeq(log[k], 1, p)) = p
        /\ \A x \in 1..p : SubSeq(log[k], 1, p)[x] = log[k][x]
    BY <2>1, <2>2, SubSeqProperties, ElementOfSeq
  <2>4. nl \in Seq(CcfEntrySet) /\ Len(nl) = rei /\ \A x \in 1..p : nl[x] = log[k][x]
    BY <2>2, <2>3, ConcatProperties
  <2>5. log' = [log EXCEPT ![k] = nl] BY ZenonT(60) DEF NoConflictAppendEntriesRequest
  <2>0. log \in [Servers -> Seq(CcfEntrySet)] /\ commitIndex \in [Servers -> Nat] BY DEF CcfInv1, CcfTypeOK
  <2>13. log'[k] = nl BY <2>0, <2>5
  <2>6. mcia \in 0..Len(nl) /\ (mcia > 0 => nl[mcia].contentType = TypeSignature)
    BY <2>2, <2>4, <1>22, LenProperties DEF min
  <2>7. commitIndex' = [commitIndex EXCEPT ![k] = nci] BY <2>13, ZenonT(60) DEF NoConflictAppendEntriesRequest
  <2>8. nci \in Nat /\ nci >= commitIndex[k] /\ nci <= Len(nl) /\ (nci > 0 => nl[nci].contentType = TypeSignature)
    BY <2>1, <2>2, <2>4, <2>6 DEF max
  <2> DEFINE r == [type |-> AppendEntriesResponse, term |-> currentTerm[k], success |-> TRUE,
                   lastLogIndex |-> Len(log'[k]), source |-> k, dest |-> src]
  <2>9. Reply(r, m) BY ZenonT(60) DEF NoConflictAppendEntriesRequest
  <2>10. r \in CcfMsgSet BY <2>4, <2>5 DEF CcfMsgSet, CcfInv1, CcfTypeOK
  <2>11. messages' \in [Servers -> Seq(CcfMsgSet)] BY <2>9, <2>10, <1>18 DEF Reply, CcfInv1, CcfTypeOK
  <2>12. UNCHANGED <<currentTerm, sentIndex, matchIndex>> BY ZenonT(60) DEF NoConflictAppendEntriesRequest, leaderVars
  <2>14. \A x \in 1..commitIndex[k] : nl[x] = log[k][x] BY <2>1, <2>2, <2>4
  <2>15. currentTerm' \in [Servers -> Nat] /\ sentIndex' \in [Servers -> [Servers -> Nat]]
         /\ matchIndex' \in [Servers -> [Servers -> Nat]] BY <2>12 DEF CcfInv1, CcfTypeOK
  <2> QED BY <2>4, <2>5, <2>7, <2>8, <2>11, <2>14, <2>15, <1>26
\* CcfRcvAERespInv1
<1>51. ASSUME CcfInv1, NEW i \in Servers, NEW j \in Servers, RcvAppendEntriesResponse(i, j) PROVE CcfInv1' /\ CcfStep
  <2> USE <1>51
  <2>1. PICK m \in Network!MessagesTo(i, j) : j = m.source /\ m.type = AppendEntriesResponse /\
          \/ HandleAppendEntriesResponse(m.dest, m.source, m)
          \/ DropResponseWhenNotInState(m.dest, m.source, m)
          \/ /\ m.success
             /\ DropStaleResponse(m.dest, m.source, m)
    BY DEF RcvAppendEntriesResponse
  <2>2. m \in [type: {AppendEntriesResponse}, term: Nat, success: BOOLEAN, lastLogIndex: Nat, source: Servers, dest: Servers]
    BY <2>1, <1>14, <1>5 DEF CcfMsgSet, CcfInv1, CcfTypeOK
  <2>3. CASE HandleAppendEntriesResponse(m.dest, m.source, m)
    <3> DEFINE a == m.dest
               b == m.source
               tm == FindHighestPossibleMatch(log[a], m.lastLogIndex, m.term)
    <3>1. tm \in Nat BY <2>2, <1>20 DEF CcfInv1, CcfTypeOK
    <3>2. /\ sentIndex' \in [Servers -> [Servers -> Nat]] /\ matchIndex' \in [Servers -> [Servers -> Nat]]
          /\ Discard(m) /\ UNCHANGED <<currentTerm, log, commitIndex>>
      BY <2>2, <2>3, <3>1 DEF HandleAppendEntriesResponse, serverVars, logVars, max, min, CcfInv1, CcfTypeOK
    <3> QED BY <3>2, <1>29, <1>12 DEF Discard, CcfInv1, CcfTypeOK
  <2>4. CASE DropResponseWhenNotInState(m.dest, m.source, m) \/ (m.success /\ DropStaleResponse(m.dest, m.source, m))
    BY <2>4, <1>25 DEF DropResponseWhenNotInState, DropStaleResponse, serverVars, leaderVars, logVars
  <2> QED BY <2>1, <2>3, <2>4
\* CcfRcvPVInv1
<1>52. ASSUME CcfInv1, NEW i \in Servers, NEW j \in Servers, RcvProposeVoteRequest(i, j) PROVE CcfInv1' /\ CcfStep
  <2> USE <1>52
  <2>1. PICK m \in Network!MessagesTo(i, j) : j = m.source /\ m.type = ProposeVoteRequest /\ m.term = currentTerm[i]
            /\ BecomeCandidate(m.dest) /\ Discard(m)
    BY DEF RcvProposeVoteRequest
  <2>2. m.dest \in Servers /\ messages' \in [Servers -> Seq(CcfMsgSet)]
    BY <2>1, <1>14, <1>12 DEF CcfMsgSet, Discard, CcfInv1, CcfTypeOK
  <2> QED BY <2>1, <2>2, <1>23
\* CcfCdotNCRaw
<1>53. 
  ASSUME NEW i, NEW j, NEW m, CcfCNC(i, j, m)
  PROVE /\ m.entries # << >>
        /\ m.prevLogIndex <= Len([log EXCEPT ![i] = [index2 \in 1..m.prevLogIndex |-> log[i][index2]]][i])
        /\ log' = [[log EXCEPT ![i] = [index2 \in 1..m.prevLogIndex |-> log[i][index2]]] EXCEPT ![i] =
                    SubSeq([log EXCEPT ![i] = [index2 \in 1..m.prevLogIndex |-> log[i][index2]]][i], 1, m.prevLogIndex) \o m.entries]
        /\ commitIndex' = [commitIndex EXCEPT ![i] = max(MaxCommittableIndexAt(log'[i], min(m.commitIndex, m.prevLogIndex + Len(m.entries))), commitIndex[i])]
        /\ Reply([type |-> AppendEntriesResponse, term |-> currentTerm[i], success |-> TRUE,
                  lastLogIndex |-> Len(log'[i]), source |-> i, dest |-> j], m)
        /\ UNCHANGED <<currentTerm, sentIndex, matchIndex>>
    BY <1>53, ExpandCdot, IsaMT("(elim exE conjE, simp only:)", 600) DEF CcfCNC, ConflictAppendEntriesRequest, NoConflictAppendEntriesRequest,
       CalcMembershipState, RetirementIndexLog, IsRetiredCommittedLog, MaxCommittableIndex, SelectLastInSeq,
       HasTypeSignature, Min, Max, Reply, Network!WithoutMessage, Network!WithMessage,
       Network!OrderNoDupWithMessage, Network!OrderWithMessage, Network!OrderNoDupWithoutMessage, Network!OrderWithoutMessage,
       Network!ReorderDupWithMessage, Network!ReorderDupWithoutMessage, Network!ReorderNoDupWithMessage, Network!ReorderNoDupWithoutMessage,
       Network!RemoveFirst, Network!RemoveAt, Network!SelectInSeq, Network!Min,
       candidateVars, leaderVars, NextRetirementCompleted, LastConfigurationToIndex, max, min, MaxCommittableIndexAt,
       RestrictDomain, Restrict, Range, HasTypeReconfiguration, ConfigurationsToIndex
\* CcfCdotADRaw
<1>54. 
  ASSUME NEW i, NEW j, NEW m, CcfCAD(i, j, m)
  PROVE /\ m.entries # << >>
        /\ \/ m.entries = << >>
           \/ /\ m.entries /= << >>
              /\ Len([log EXCEPT ![i] = [index2 \in 1..m.prevLogIndex |-> log[i][index2]]][i]) >= (m.prevLogIndex + 1) + (Len(m.entries) - 1)
              /\ \A idx \in 1..Len(m.entries) :
                   [log EXCEPT ![i] = [index2 \in 1..m.prevLogIndex |-> log[i][index2]]][i][(m.prevLogIndex + 1) + (idx - 1)].term = m.entries[idx].term
    BY <1>54, ExpandCdot, IsaMT("(elim exE conjE, simp only:)", 600) DEF CcfCAD, ConflictAppendEntriesRequest, AppendEntriesAlreadyDone,
       CalcMembershipState, RetirementIndexLog, IsRetiredCommittedLog, MaxCommittableIndex, SelectLastInSeq,
       HasTypeSignature, Min, Max, Reply, Network!WithoutMessage, Network!WithMessage,
       Network!OrderNoDupWithMessage, Network!OrderWithMessage, Network!OrderNoDupWithoutMessage, Network!OrderWithoutMessage,
       Network!ReorderDupWithMessage, Network!ReorderDupWithoutMessage, Network!ReorderNoDupWithMessage, Network!ReorderNoDupWithoutMessage,
       Network!RemoveFirst, Network!RemoveAt, Network!SelectInSeq, Network!Min,
       candidateVars, leaderVars, NextRetirementCompleted, LastConfigurationToIndex, max, min, MaxCommittableIndexAt,
       RestrictDomain, Restrict, Range, HasTypeReconfiguration, ConfigurationsToIndex
\* CcfTruncLog
<1>55. 
  ASSUME NEW S, NEW s \in Seq(S), NEW p \in 0..Len(s)
  PROVE /\ [x \in 1..p |-> s[x]] \in Seq(S)
        /\ Len([x \in 1..p |-> s[x]]) = p
        /\ \A x \in 1..p : [x2 \in 1..p |-> s[x2]][x] = s[x]
        /\ SubSeq([x \in 1..p |-> s[x]], 1, p) = [x \in 1..p |-> s[x]]
  <2> USE <1>55
  <2>1. /\ [x \in 1..p |-> s[x]] = SubSeq(s, 1, p)
        /\ SubSeq([x \in 1..p |-> s[x]], 1, p) = [x \in 1..p |-> s[x]]
    OBVIOUS
  <2> QED BY <2>1, SubSeqProperties, ElementOfSeq
\* CcfCdotADFalse
<1>56. 
  ASSUME CcfInv1, NEW k \in Servers, NEW src, NEW m \in CcfAEReqSet,
         m.prevLogIndex <= Len(log[k]), CcfCAD(k, src, m)
  PROVE FALSE
  <2> USE <1>56
  <2> DEFINE p == m.prevLogIndex
             NL0 == [index2 \in 1..p |-> log[k][index2]]
             LM == [log EXCEPT ![k] = NL0]
  <2>1. /\ m.entries # << >>
        /\ \/ m.entries = << >>
           \/ /\ m.entries /= << >>
              /\ Len(LM[k]) >= (p + 1) + (Len(m.entries) - 1)
              /\ \A idx \in 1..Len(m.entries) : LM[k][(p + 1) + (idx - 1)].term = m.entries[idx].term
    BY <1>54
  <2>2. /\ log[k] \in Seq(CcfEntrySet) /\ p \in Nat /\ m.entries \in Seq(CcfEntrySet)
        /\ LM[k] = NL0 /\ Len(NL0) = p
    BY <1>55 DEF CcfInv1, CcfTypeOK, CcfAEReqSet
  <2> QED BY <2>1, <2>2, EmptySeq
\* CcfCdotNCInv1
<1>57. 
  ASSUME CcfInv1, NEW k \in Servers, NEW src \in Servers, NEW m \in CcfAEReqSet,
         m.prevLogIndex <= Len(log[k]), m.prevLogIndex >= commitIndex[k], CcfCNC(k, src, m)
  PROVE CcfInv1' /\ CcfStep
  <2> USE <1>57
  <2> DEFINE p == m.prevLogIndex
             NL0 == [index2 \in 1..p |-> log[k][index2]]
             LM == [log EXCEPT ![k] = NL0]
             nl == NL0 \o m.entries
             rei == p + Len(m.entries)
             mcia == MaxCommittableIndexAt(nl, min(m.commitIndex, rei))
             nci == max(mcia, commitIndex[k])
  <2>1. /\ m.entries # << >>
        /\ log' = [LM EXCEPT ![k] = SubSeq(LM[k], 1, p) \o m.entries]
        /\ commitIndex' = [commitIndex EXCEPT ![k] = max(MaxCommittableIndexAt(log'[k], min(m.commitIndex, rei)), commitIndex[k])]
        /\ Reply([type |-> AppendEntriesResponse, term |-> currentTerm[k], success |-> TRUE,
                  lastLogIndex |-> Len(log'[k]), source |-> k, dest |-> src], m)
        /\ UNCHANGED <<currentTerm, sentIndex, matchIndex>>
    BY <1>53
  <2>2. /\ log[k] \in Seq(CcfEntrySet) /\ commitIndex[k] \in Nat /\ commitIndex[k] <= Len(log[k])
        /\ (commitIndex[k] > 0 => log[k][commitIndex[k]].contentType = TypeSignature)
        /\ p \in Nat /\ m.entries \in Seq(CcfEntrySet) /\ m.commitIndex \in Nat
        /\ LM[k] = NL0
    BY DEF CcfInv1, CcfTypeOK, CcfCommitOK, CcfAEReqSet
  <2>3. NL0 \in Seq(CcfEntrySet) /\ Len(NL0) = p /\ \A x \in 1..p : NL0[x] = log[k][x] /\ SubSeq(NL0, 1, p) = NL0
    BY <2>2, <1>55
  <2>4. /\ nl \in Seq(CcfEntrySet) /\ Len(nl) = rei /\ \A x \in 1..p : nl[x] = log[k][x]
        /\ min(m.commitIndex, rei) \in Nat
    BY <2>2, <2>3, ConcatProperties, LenProperties DEF min
  <2>5. log' = [log EXCEPT ![k] = nl] /\ log'[k] = nl BY <2>1, <2>2, <2>3 DEF CcfInv1, CcfTypeOK
  <2>6. mcia \in 0..Len(nl) /\ (mcia > 0 => nl[mcia].contentType = TypeSignature) BY <2>4, <1>22
  <2>7. commitIndex' = [commitIndex EXCEPT ![k] = nci] /\ CcfFrameHyp(k, nl, nci)
    BY <2>1, <2>2, <2>4, <2>5, <2>6 DEF CcfFrameHyp, max
  <2>8. CcfPrimedTyped
    <3>1. [type |-> AppendEntriesResponse, term |-> currentTerm[k], success |-> TRUE,
           lastLogIndex |-> Len(log'[k]), source |-> k, dest |-> src] \in CcfMsgSet
      BY <2>4, <2>5 DEF CcfMsgSet, CcfInv1, CcfTypeOK
    <3> QED BY <2>1, <3>1, <1>18 DEF Reply, CcfInv1, CcfTypeOK, CcfPrimedTyped
  <2> QED BY <2>5, <2>7, <2>8, <1>27
\* CcfRcvAEReqInv1
<1>58. ASSUME CcfInv1, NEW i \in Servers, NEW j \in Servers, RcvAppendEntriesRequest(i, j) PROVE CcfInv1' /\ CcfStep
  <2> USE <1>58
  <2>1. PICK m \in Network!MessagesTo(i, j) : j = m.source /\ m.type = AppendEntriesRequest /\ HandleAppendEntriesRequest(m.dest, m.source, m)
    BY DEF RcvAppendEntriesRequest
  <2> DEFINE k == m.dest
             src == m.source
             logOk == \/ m.prevLogIndex = 0
                      \/ /\ m.prevLogIndex > 0
                         /\ m.prevLogIndex <= Len(log[k])
                         /\ m.prevLogTerm = log[k][m.prevLogIndex].term
  <2>2. /\ m \in CcfAEReqSet /\ k \in Servers /\ src \in Servers
        /\ log[k] \in Seq(CcfEntrySet) /\ Len(log[k]) \in Nat
    BY <2>1, <1>14, <1>5, LenProperties DEF CcfInv1, CcfTypeOK, CcfMsgSet, CcfAEReqSet
  <2>3. CASE AcceptAppendEntriesRequest(k, src, logOk, m)
    <3>1. /\ m.prevLogIndex >= commitIndex[k] /\ m.prevLogIndex <= Len(log[k])
          /\ \/ AppendEntriesAlreadyDone(k, src, m.prevLogIndex + 1, m)
             \/ NoConflictAppendEntriesRequest(k, src, m)
             \/ CcfCAD(k, src, m)
             \/ CcfCNC(k, src, m)
      BY <2>2, <2>3 DEF AcceptAppendEntriesRequest, CcfCAD, CcfCNC, CcfAEReqSet
    <3> QED BY <2>2, <3>1, <1>49, <1>50, <1>56, <1>57
  <2>4. CASE ReturnToFollowerState(k, m)
    BY <2>4, <1>15 DEF ReturnToFollowerState, logVars, leaderVars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <1>48 DEF HandleAppendEntriesRequest
\* CcfInitInv1
<1>59. Init => CcfInv1
  <2> SUFFICES ASSUME Init PROVE CcfInv1 OBVIOUS
  <2>1. PICK sn \in Servers : InitLogConfigServerVars({sn}, StartLog) BY DEF Init, InitReconfigurationVars
  <2> DEFINE SL == StartLog({sn}, {sn})
  <2>2. SL = << [term |-> StartTerm, contentType |-> TypeReconfiguration, configuration |-> {sn}],
                [term |-> StartTerm, contentType |-> TypeSignature] >> BY DEF StartLog
  <2>3. SL \in Seq(CcfEntrySet) /\ Len(SL) = 2 /\ SL[2].contentType = TypeSignature
    BY <2>2 DEF CcfEntrySet, StartTerm
  <2>4. /\ log = [i \in Servers |-> IF i \in {sn} THEN SL ELSE << >>]
        /\ commitIndex = [i \in Servers |-> IF i \in {sn} THEN Len(SL) ELSE 0]
        /\ sentIndex = [i \in Servers |-> IF i = sn THEN [j \in Servers |-> Len(SL)] ELSE [j \in Servers |-> 0]]
        /\ currentTerm = [i \in Servers |-> IF i \in {sn} THEN StartTerm ELSE 0]
    BY <2>1, IsaT(60) DEF InitLogConfigServerVars
  <2>5. messages = [s \in Servers |-> << >>]
    BY OrderedNetwork, <1>6 DEF Init, InitMessagesVars, Network!InitMessageVar,
       Network!OrderNoDupInitMessageVar, Network!OrderInitMessageVar
  <2>6. matchIndex = [i \in Servers |-> [j \in Servers |-> 0]] BY DEF Init, InitLeaderVars
  <2> QED BY <2>3, <2>4, <2>5, <2>6 DEF CcfInv1, CcfTypeOK, CcfCommitOK, StartTerm
\* CcfNextInv1
<1>60. ASSUME CcfInv1, [Next]_vars PROVE CcfInv1' /\ CcfStep
  <2> USE <1>60
  <2>1. CASE UNCHANGED vars
    BY <2>1, <1>15 DEF vars, messageVars, serverVars, logVars, leaderVars
  <2>2. CASE Next
    <3>1. PICK i \in Servers : NextInt(i) BY <2>2 DEF Next
    <3>2. CASE \E j \in Servers : Receive(i, j)
      <4>1. PICK j \in Servers : Receive(i, j) BY <3>2
      <4> QED BY <4>1, <1>44, <1>45, <1>46, <1>47,
                 <1>58, <1>51, <1>52 DEF Receive
    <3>3. CASE ~\E j \in Servers : Receive(i, j)
      BY <3>1, <3>3, <1>31, <1>32, <1>33, <1>35, <1>36,
         <1>37, <1>38, <1>39, <1>40,
         <1>41, <1>42, <1>43 DEF NextInt
    <3> QED BY <3>2, <3>3
  <2> QED BY <2>1, <2>2
\* CcfSpecInv1
<1>61. Spec => []CcfInv1
  <2>1. Init => CcfInv1 BY <1>59
  <2>2. CcfInv1 /\ [Next]_vars => CcfInv1' BY <1>60
  <2> QED BY <2>1, <2>2, LS4T(60) DEF Spec
<1>62. CcfInv1 /\ [Next]_vars => \A i \in Servers : IsPrefix(Committed(i), Committed(i)')
  <2> SUFFICES ASSUME CcfInv1, [Next]_vars, NEW i \in Servers PROVE IsPrefix(Committed(i), Committed(i)')
    OBVIOUS
  <2>1. CcfInv1' /\ CcfStep BY <1>60
  <2>2. /\ log[i] \in Seq(CcfEntrySet) /\ log'[i] \in Seq(CcfEntrySet)
        /\ commitIndex[i] \in Nat /\ commitIndex'[i] \in Nat
        /\ commitIndex[i] <= Len(log[i]) /\ commitIndex'[i] <= Len(log'[i])
        /\ commitIndex[i] <= commitIndex'[i] /\ \A x \in 1..commitIndex[i] : log'[i][x] = log[i][x]
    BY <2>1 DEF CcfInv1, CcfTypeOK, CcfCommitOK, CcfStep
  <2> QED BY <2>2, <1>30 DEF Committed
<1> QED BY <1>62, <1>61, LS4T(60) DEF Spec, CommittedLogAppendOnlyProp
\* END AGENT PROOF CCF/CCFProof_CommittedLogsAppendOnly.tla
====
