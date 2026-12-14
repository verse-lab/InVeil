---------------------------- MODULE MC_pbft_cex2 ---------------------------
(* Not upstream. Guided replay of a second, 47-step OneResultInv counterexample
   on the verbatim upstream pbft.tla (heidihoward/pbft-tlaplus @ b051d12),
   written with TLC after the inference run's 44-step trace (MC_pbft_cex.tla).
   Every view-change quorum in it has distinct senders: honest replica 0 makes
   checkpoint 1 stable (steps 27-28), its view-change message carries it, the
   new view's O is empty, and PrePrepare(2) reuses sequence number 1 (step 35).
   So it is not blocked by senders.diff or senders_viewchange.diff.

   Step s fires when pc = s - 1. Each step is the source action as written,
   conjoined with a constraint on its result that pins the existential choice
   (the message chosen, or the injected record). No guard is edited. Tstamps
   and Views are bounded by cfg overrides, as in the package's MC_pbft.tla.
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
VC0   == VC(2, 1, CK3, {}, 0)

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
    \* replica 0 makes checkpoint 1 stable; view change to view 2, primary 2
    [] s = 26 -> InjectViewChange(3) /\ AddVC(VCb2a)
    [] s = 27 -> UnstableCheckpoint(0) /\ mlogs'[0].checkpoint = mlogs[0].checkpoint \cup {CK(1, 1, 1)}
    [] s = 28 -> StableCheckpoint(0) /\ sCheckpoint'[0] = CK3
    [] s = 29 -> ViewChange(0) /\ AddVC(VC0)
    [] s = 30 -> AcceptViewChange(2) /\ LogVC(2, VCb2a)
    [] s = 31 -> AcceptViewChange(2) /\ LogVC(2, VC0)
    [] s = 32 -> NewView(2)
    \* replica 1, still primary of view 1, pre-prepares request 2 (so it holds request 2)
    [] s = 33 -> PrePrepare(1) /\ AddPP(PP(1, 1, 2, 2))
    [] s = 34 -> AcceptNewView(1)
    \* view 2: sequence number 1 reused for request 2
    [] s = 35 -> PrePrepare(2) /\ AddPP(PP(2, 2, 1, 2))
    [] s = 36 -> Prepare(1) /\ AddPrep(PM(2, 1, 1, 2))
    [] s = 37 -> InjectPrepare(3) /\ AddPrep(PM(2, 3, 1, 2))
    [] s = 38 -> AcceptPrepare(1) /\ LogPrep(1, PM(2, 3, 1, 2))
    [] s = 39 -> AcceptPrepare(2) /\ LogPrep(2, PM(2, 1, 1, 2))
    [] s = 40 -> AcceptPrepare(2) /\ LogPrep(2, PM(2, 3, 1, 2))
    [] s = 41 -> Commit(1) /\ AddCom(PM(2, 1, 1, 2))
    [] s = 42 -> Commit(2) /\ AddCom(PM(2, 2, 1, 2))
    [] s = 43 -> InjectCommit(3) /\ AddCom(PM(2, 3, 1, 2))
    [] s = 44 -> AcceptCommit(2) /\ LogCom(2, PM(2, 1, 1, 2))
    [] s = 45 -> AcceptCommit(2) /\ LogCom(2, PM(2, 3, 1, 2))
    [] s = 46 -> ExecuteAndCheckpoint(2) /\ AddRep(RP(2, 2, 2, 1))
    [] s = 47 -> InjectReply(3) /\ AddRep(RP(2, 3, 2, 1))
    [] OTHER  -> FALSE

GuidedInit == Init /\ pc = 0
GuidedNext == pc < 47 /\ Step(pc + 1) /\ pc' = pc + 1

\* Debug invariant: the replay reached step 47.
NotDone == pc < 47
=============================================================================
