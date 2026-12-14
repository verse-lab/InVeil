---------------------------- MODULE MC_pbft_cex ----------------------------
(* Guided replay of a 44-step OneResultInv counterexample on ../pbft.tla
   (unmodified, commit b051d12). The trace was found by an invariant-inference
   tool; a Byzantine replica's two view-change messages complete the view-2
   quorum.

   Step s fires when pc = s - 1. Each step is the source action as written,
   conjoined with a constraint on its result that pins the existential choice
   (the message chosen, or the injected record). No guard is edited. Tstamps
   and Views are bounded by cfg overrides, as MCpbft.tla bounds them.
   If a step is not enabled, TLC reports a deadlock at that pc. *)
EXTENDS pbft, TLC

CONSTANTS MaxT, MaxView

VARIABLE pc

MCTstamps == 1..MaxT
MCViews == 0..MaxView

\* Message constructors (record field order is irrelevant in TLA+).
PP(v, p, n, d)   == [v |-> v, p |-> p, n |-> n, d |-> d]
PM(v, i, n, d)   == [v |-> v, i |-> i, n |-> n, d |-> d]   \* prepare / commit
RP(v, i, t, r)   == [v |-> v, i |-> i, t |-> t, r |-> r]
CK(n, d, i)      == [n |-> n, d |-> d, i |-> i]
VC(v, n, c, p, i) == [v |-> v, n |-> n, c |-> c, p |-> p, i |-> i]

\* Pins on the result of a step.
AddPP(m)    == msgs'.preprepare = msgs.preprepare \cup {m}
AddPrep(m)  == msgs'.prepare = msgs.prepare \cup {m}
AddCom(m)   == msgs'.commit = msgs.commit \cup {m}
AddRep(m)   == msgs'.reply = msgs.reply \cup {m}
AddCk(m)    == msgs'.checkpoint = msgs.checkpoint \cup {m}
AddVC(m)    == msgs'.viewchange = msgs.viewchange \cup {m}
LogPrep(i, m) == mlogs'[i].prepare = mlogs[i].prepare \cup {m}
LogCom(i, m)  == mlogs'[i].commit = mlogs[i].commit \cup {m}
LogVC(i, m)   == mlogs'[i].viewchange = mlogs[i].viewchange \cup {m}

CK3 == {CK(1, 1, 0), CK(1, 1, 1), CK(1, 1, 3)}
VCb1  == VC(1, 0, {}, {}, 3)
VC21  == VC(1, 0, {}, {}, 2)
VCb2a == VC(2, 0, {}, {}, 3)
VCb2b == VC(2, 1, CK3, {}, 3)

Step(s) ==
  CASE s = 1  -> PrePrepare(0) /\ AddPP(PP(0, 0, 1, 1))
    [] s = 2  -> PrePrepare(0) /\ AddPP(PP(0, 0, 2, 2))
    [] s = 3  -> InjectViewChange(3) /\ AddVC(VCb1)
    [] s = 4  -> ViewChange(2) /\ AddVC(VC21)
    [] s = 5  -> AcceptViewChange(1) /\ LogVC(1, VCb1)
    [] s = 6  -> AcceptViewChange(1) /\ LogVC(1, VC21)
    [] s = 7  -> NewView(1)
    [] s = 8  -> AcceptNewView(0)
    [] s = 9  -> AcceptNewView(2)
    \* view 1, primary 1
    [] s = 10 -> PrePrepare(1) /\ AddPP(PP(1, 1, 1, 1))
    [] s = 11 -> Prepare(0) /\ AddPrep(PM(1, 0, 1, 1))
    [] s = 12 -> InjectPrepare(3) /\ AddPrep(PM(1, 3, 1, 1))
    [] s = 13 -> AcceptPrepare(0) /\ LogPrep(0, PM(1, 3, 1, 1))
    [] s = 14 -> AcceptPrepare(1) /\ LogPrep(1, PM(1, 0, 1, 1))
    [] s = 15 -> AcceptPrepare(1) /\ LogPrep(1, PM(1, 3, 1, 1))
    [] s = 16 -> Commit(0) /\ AddCom(PM(1, 0, 1, 1))
    [] s = 17 -> Commit(1) /\ AddCom(PM(1, 1, 1, 1))
    [] s = 18 -> InjectCommit(3) /\ AddCom(PM(1, 3, 1, 1))
    [] s = 19 -> AcceptCommit(0) /\ LogCom(0, PM(1, 1, 1, 1))
    [] s = 20 -> AcceptCommit(0) /\ LogCom(0, PM(1, 3, 1, 1))
    [] s = 21 -> ExecuteAndCheckpoint(0) /\ AddRep(RP(1, 0, 1, 1))
    [] s = 22 -> AcceptCommit(1) /\ LogCom(1, PM(1, 0, 1, 1))
    [] s = 23 -> AcceptCommit(1) /\ LogCom(1, PM(1, 3, 1, 1))
    [] s = 24 -> ExecuteAndCheckpoint(1) /\ AddRep(RP(1, 1, 1, 1))
    [] s = 25 -> InjectCheckpoint(3) /\ AddCk(CK(1, 1, 3))
    \* view change to view 2, primary 2
    [] s = 26 -> InjectViewChange(3) /\ AddVC(VCb2a)
    [] s = 27 -> InjectViewChange(3) /\ AddVC(VCb2b)
    [] s = 28 -> AcceptViewChange(2) /\ LogVC(2, VCb2a)
    [] s = 29 -> AcceptViewChange(2) /\ LogVC(2, VCb2b)
    [] s = 30 -> NewView(2)
    [] s = 31 -> AcceptNewView(0)
    \* view 2: sequence number 1 reused for request 2
    [] s = 32 -> PrePrepare(2) /\ AddPP(PP(2, 2, 1, 2))
    [] s = 33 -> Prepare(0) /\ AddPrep(PM(2, 0, 1, 2))
    [] s = 34 -> InjectPrepare(3) /\ AddPrep(PM(2, 3, 1, 2))
    [] s = 35 -> AcceptPrepare(0) /\ LogPrep(0, PM(2, 3, 1, 2))
    [] s = 36 -> AcceptPrepare(2) /\ LogPrep(2, PM(2, 0, 1, 2))
    [] s = 37 -> AcceptPrepare(2) /\ LogPrep(2, PM(2, 3, 1, 2))
    [] s = 38 -> Commit(0) /\ AddCom(PM(2, 0, 1, 2))
    [] s = 39 -> Commit(2) /\ AddCom(PM(2, 2, 1, 2))
    [] s = 40 -> InjectCommit(3) /\ AddCom(PM(2, 3, 1, 2))
    [] s = 41 -> AcceptCommit(2) /\ LogCom(2, PM(2, 0, 1, 2))
    [] s = 42 -> AcceptCommit(2) /\ LogCom(2, PM(2, 3, 1, 2))
    [] s = 43 -> ExecuteAndCheckpoint(2) /\ AddRep(RP(2, 2, 2, 1))
    [] s = 44 -> InjectReply(3) /\ AddRep(RP(2, 3, 2, 1))
    [] OTHER  -> FALSE

GuidedInit == Init /\ pc = 0
GuidedNext == pc < 44 /\ Step(pc + 1) /\ pc' = pc + 1

\* Debug invariant: the replay reached step 44.
NotDone == pc < 44
=============================================================================
