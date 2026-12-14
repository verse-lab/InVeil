---- MODULE TPaxosWithProof ----
EXTENDS TPaxosWithProofDefs

(***************************************************************************)
(* Inductive invariant.                                                    *)
(***************************************************************************)
HRec == [maxBal : Int, maxVBal : Int, maxVVal : Value \cup {None}]

HOwn(n) == n.state[n.from]

HVote(n) == HOwn(n).maxBal = HOwn(n).maxVBal

HType(st, ms) ==
  /\ st \in [Participant -> [Participant -> HRec]]
  /\ \A m \in ms : /\ m.from \in Participant
                   /\ m.state \in [Participant -> HRec]
                   /\ m.from \notin m.to

HBnd(st, L, q) ==
  /\ L.maxVBal <= L.maxBal
  /\ L.maxBal <= st[q][q].maxBal
  /\ L.maxVBal <= st[q][q].maxVBal

HGap(ms, L, q) ==
  \A n \in ms : (n.from = q /\ HVote(n)) =>
                   \/ HOwn(n).maxVBal <= L.maxVBal
                   \/ L.maxBal <= HOwn(n).maxVBal

HWit(ms, L) ==
  0 <= L.maxVBal => \E n \in ms : /\ HVote(n)
                                  /\ HOwn(n).maxVBal = L.maxVBal
                                  /\ HOwn(n).maxVVal = L.maxVVal

HLoc(st, ms, L, q) == HBnd(st, L, q) /\ HGap(ms, L, q) /\ HWit(ms, L)

HOneVal(ms) ==
  \A m1, m2 \in ms : (/\ HVote(m1)
                      /\ HVote(m2)
                      /\ HOwn(m1).maxVBal = HOwn(m2).maxVBal
                      /\ 0 <= HOwn(m1).maxVBal)
                     => HOwn(m1).maxVVal = HOwn(m2).maxVVal

HVotedIn(ms, a, c, v) ==
  \E n \in ms : n.from = a /\ HVote(n) /\ HOwn(n).maxVBal = c /\ HOwn(n).maxVVal = v

HNoVote(ms, a, c) ==
  \A n \in ms : (n.from = a /\ HVote(n)) => HOwn(n).maxVBal # c

HSafeAt(st, ms, b, v) ==
  \A c \in 0..(b-1) : \E Q \in Quorum : \A a \in Q :
     \/ HVotedIn(ms, a, c, v)
     \/ c < st[a][a].maxBal /\ HNoVote(ms, a, c)

HSafe(st, ms) ==
  \A m \in ms : HVote(m) => HSafeAt(st, ms, HOwn(m).maxVBal, HOwn(m).maxVVal)

HInv(st, ms) ==
  /\ HType(st, ms)
  /\ \A x, y \in Participant : HLoc(st, ms, st[x][y], y)
  /\ \A m \in ms : \A y \in Participant : HLoc(st, ms, m.state[y], y)
  /\ HOneVal(ms)
  /\ HSafe(st, ms)

GivenInvariant == HInv(state, msgs)

\* BEGIN AGENT HELPERS
\* END AGENT HELPERS

THEOREM Consistent == /\ (Spec => []Consistency)
    /\ (GivenInvariant => Consistency)
    /\ (Init => GivenInvariant)
    /\ ([][GivenInvariant /\ Next => GivenInvariant']_vars)
\* BEGIN AGENT PROOF tlaplus_examples_TencentPaxos/TPaxosWithProof_Consistent.tla
PROOF OMITTED
\* END AGENT PROOF tlaplus_examples_TencentPaxos/TPaxosWithProof_Consistent.tla
====
