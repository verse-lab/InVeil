import VeilRefinement.TLA
import VeilRefinement.TLA.FinSet
open TLA

/-! Each source clause of `given-invariants.lean` that was split (the clause as translated
before the split, text copied verbatim) is equivalent to the conjunction of the clauses it was
split into. The model's symbols are left abstract: the equivalences are propositional, so they
hold for every model. -/

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

inductive EntryKind | ValueEntry | ConfigEntry
inductive MsgKind | RequestVoteRequest | RequestVoteResponse | AppendEntriesRequest | AppendEntriesResponse
inductive SubKind | Replicate | Heartbeat | NoSub
inductive role | Follower | Candidate | Leader
open role

def maxI (a b : Int) : Int := if a ≥ b then a else b

variable {server value serverSet logEntry logSeq message electionRec commitRec : Type}
  [TLA.FinSet server serverSet] [TLA.TSeq logEntry logSeq]
variable (currentTerm commitIndex persistedTerm persistedVoteTerm pendingVoteTerm : server → Int)
variable (committedConfigIndex latestConfigIndex : server → Int)
variable (votedFor persistedVotedFor pendingVoteCand : server → server)
variable (votedForDef persistedVotedForDef pendingVoteDef : server → Prop)
variable (logs : server → logSeq) (pcRole : server → role)
variable (nextIndex matchIndex : server → server → Int)
variable (votesGranted latestConfig : server → serverSet) (allServers : serverSet)
variable (messages : message → Int)
variable (electionHistory : electionRec → Prop) (commitHistory : commitRec → Prop)
variable (entryTerm : logEntry → Int) (entryKind : logEntry → EntryKind)
variable (entryConfig : logEntry → serverSet) (entryValue : logEntry → value)
variable (isValue : value → Prop) (NilValue : value)
variable (mtype : message → MsgKind) (msubtype : message → SubKind)
variable (mterm mlastLogTerm mlastLogIndex mprevLogIndex mprevLogTerm mcommitIndex mmatchIndex : message → Int)
variable (mvoteGranted msuccess : message → Bool) (mentries : message → logSeq)
variable (msource mdest : message → server)
variable (eserver : electionRec → server) (eterm : electionRec → Int) (eentries : electionRec → logSeq)
variable (cserver : commitRec → server) (cterm : commitRec → Int) (centries : commitRec → logSeq)
variable (configAt : serverSet → logSeq → Int → serverSet) (lastConfigIndex : logSeq → Int)

theorem split_HRTypeOK_log :
  (    ∀ s : server, ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs s) → 0 ≤ entryTerm (TSeq.nth (logs s) k) ∧ (isValue (entryValue (TSeq.nth (logs s) k)) ∨ entryValue (TSeq.nth (logs s) k) = NilValue)) ↔
  ((    ∀ s : server, ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs s) → 0 ≤ entryTerm (TSeq.nth (logs s) k)) ∧
  (    ∀ s : server, ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs s) → (isValue (entryValue (TSeq.nth (logs s) k)) ∨ entryValue (TSeq.nth (logs s) k) = NilValue))) := by
  grind

theorem split_HRInvHist :
  (    (∀ e : electionRec, electionHistory e →
        0 ≤ eterm e ∧ ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (eentries e) → 0 ≤ entryTerm (TSeq.nth (eentries e) j) ∧ (isValue (entryValue (TSeq.nth (eentries e) j)) ∨ entryValue (TSeq.nth (eentries e) j) = NilValue)) ∧
      (∀ c : commitRec, commitHistory c →
        0 ≤ cterm c ∧ ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (centries c) → 0 ≤ entryTerm (TSeq.nth (centries c) j) ∧ (isValue (entryValue (TSeq.nth (centries c) j)) ∨ entryValue (TSeq.nth (centries c) j) = NilValue))) ↔
  ((    ∀ e : electionRec, electionHistory e → 0 ≤ eterm e) ∧
  (    ∀ e : electionRec, electionHistory e → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (eentries e) → 0 ≤ entryTerm (TSeq.nth (eentries e) j)) ∧
  (    ∀ e : electionRec, electionHistory e → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (eentries e) → (isValue (entryValue (TSeq.nth (eentries e) j)) ∨ entryValue (TSeq.nth (eentries e) j) = NilValue)) ∧
  (    ∀ c : commitRec, commitHistory c → 0 ≤ cterm c) ∧
  (    ∀ c : commitRec, commitHistory c → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (centries c) → 0 ≤ entryTerm (TSeq.nth (centries c) j)) ∧
  (    ∀ c : commitRec, commitHistory c → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (centries c) → (isValue (entryValue (TSeq.nth (centries c) j)) ∨ entryValue (TSeq.nth (centries c) j) = NilValue))) := by
  grind

theorem split_HRInvTerm :
  (    ∀ s : server,
        currentTerm s = persistedTerm s ∧
        persistedVoteTerm s ≤ currentTerm s ∧
        (pendingVoteDef s →
          pendingVoteTerm s ≤ currentTerm s ∧
          persistedVoteTerm s < pendingVoteTerm s ∧
          (pendingVoteTerm s = currentTerm s → (votedForDef s ∧ votedFor s = pendingVoteCand s)) ∧
          (pendingVoteTerm s < currentTerm s → ¬ votedForDef s)) ∧
        (pcRole s ≠ Follower → (votedForDef s ∧ votedFor s = s) ∧ ¬ pendingVoteDef s ∧ currentTerm s ≥ 1)) ↔
  ((    ∀ s : server, currentTerm s = persistedTerm s) ∧
  (    ∀ s : server, persistedVoteTerm s ≤ currentTerm s) ∧
  (    ∀ s : server, pendingVoteDef s → pendingVoteTerm s ≤ currentTerm s) ∧
  (    ∀ s : server, pendingVoteDef s → persistedVoteTerm s < pendingVoteTerm s) ∧
  (    ∀ s : server, pendingVoteDef s → pendingVoteTerm s = currentTerm s → (votedForDef s ∧ votedFor s = pendingVoteCand s)) ∧
  (    ∀ s : server, pendingVoteDef s → pendingVoteTerm s < currentTerm s → ¬ votedForDef s) ∧
  (    ∀ s : server, pcRole s ≠ Follower → (votedForDef s ∧ votedFor s = s)) ∧
  (    ∀ s : server, pcRole s ≠ Follower → ¬ pendingVoteDef s) ∧
  (    ∀ s : server, pcRole s ≠ Follower → currentTerm s ≥ 1)) := by
  grind

theorem split_HRInvMsgTerm :
  (    ∀ m : message, 0 < messages m →
        mterm m ≤ currentTerm (msource m) ∧ msource m ≠ mdest m ∧
        ((mtype m = MsgKind.RequestVoteRequest ∧ pcRole (msource m) = Candidate ∧ mterm m = currentTerm (msource m)) →
          mlastLogTerm m = (if TSeq.len (logs (msource m)) > 0 then entryTerm (TSeq.nth (logs (msource m)) (TSeq.len (logs (msource m)))) else 0) ∧ mlastLogIndex m = TSeq.len (logs (msource m))) ∧
        ((mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true) → ∃ e : electionRec, electionHistory e ∧ eserver e = mdest m ∧ eterm e = mterm m)) ↔
  ((    ∀ m : message, 0 < messages m → mterm m ≤ currentTerm (msource m)) ∧
  (    ∀ m : message, 0 < messages m → msource m ≠ mdest m) ∧
  (    ∀ m : message, 0 < messages m →
        (mtype m = MsgKind.RequestVoteRequest ∧ pcRole (msource m) = Candidate ∧ mterm m = currentTerm (msource m)) →
        mlastLogTerm m = (if TSeq.len (logs (msource m)) > 0 then entryTerm (TSeq.nth (logs (msource m)) (TSeq.len (logs (msource m)))) else 0)) ∧
  (    ∀ m : message, 0 < messages m →
        (mtype m = MsgKind.RequestVoteRequest ∧ pcRole (msource m) = Candidate ∧ mterm m = currentTerm (msource m)) →
        mlastLogIndex m = TSeq.len (logs (msource m))) ∧
  (    ∀ m : message, 0 < messages m →
        (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true) → ∃ e : electionRec, electionHistory e ∧ eserver e = mdest m ∧ eterm e = mterm m)) := by
  grind

theorem split_HRInvVote :
  (    (∀ (v c : server) (T : Int), 0 ≤ T → ((∃ m : message, 0 < messages m ∧ (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true ∧
              msource m = v ∧ mdest m = c) ∧ mterm m = T) ∨
            (pcRole c ≠ Follower ∧ currentTerm c = T ∧ FinSet.mem v (votesGranted c))) →
        T ≤ currentTerm c ∧ (currentTerm v > T ∨ (currentTerm v = T ∧ (votedForDef v ∧ votedFor v = c) ∧ persistedVoteTerm v = T ∧ (persistedVotedForDef v ∧ persistedVotedFor v = c)))) ∧
      (∀ v : server, pendingVoteDef v → pendingVoteCand v ≠ v ∧ pendingVoteTerm v ≤ currentTerm (pendingVoteCand v)) ∧
      (∀ (v c1 c2 : server) (T : Int), 0 ≤ T → (((∃ m1 : message, 0 < messages m1 ∧ (mtype m1 = MsgKind.RequestVoteResponse ∧ mvoteGranted m1 = true ∧
              msource m1 = v ∧ mdest m1 = c1) ∧ mterm m1 = T) ∨
            (pcRole c1 ≠ Follower ∧ currentTerm c1 = T ∧ FinSet.mem v (votesGranted c1))) ∨
            (pendingVoteDef v ∧ pendingVoteCand v = c1 ∧ pendingVoteTerm v = T)) →
        (((∃ m2 : message, 0 < messages m2 ∧ (mtype m2 = MsgKind.RequestVoteResponse ∧ mvoteGranted m2 = true ∧
              msource m2 = v ∧ mdest m2 = c2) ∧ mterm m2 = T) ∨
            (pcRole c2 ≠ Follower ∧ currentTerm c2 = T ∧ FinSet.mem v (votesGranted c2))) ∨
            (pendingVoteDef v ∧ pendingVoteCand v = c2 ∧ pendingVoteTerm v = T)) → c1 = c2)) ↔
  ((    ∀ (v c : server) (T : Int), 0 ≤ T → ((∃ m : message, 0 < messages m ∧ (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true ∧
              msource m = v ∧ mdest m = c) ∧ mterm m = T) ∨
            (pcRole c ≠ Follower ∧ currentTerm c = T ∧ FinSet.mem v (votesGranted c))) →
        T ≤ currentTerm c) ∧
  (    ∀ (v c : server) (T : Int), 0 ≤ T → ((∃ m : message, 0 < messages m ∧ (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true ∧
              msource m = v ∧ mdest m = c) ∧ mterm m = T) ∨
            (pcRole c ≠ Follower ∧ currentTerm c = T ∧ FinSet.mem v (votesGranted c))) →
        currentTerm v > T ∨ (currentTerm v = T ∧ (votedForDef v ∧ votedFor v = c) ∧ persistedVoteTerm v = T ∧ (persistedVotedForDef v ∧ persistedVotedFor v = c))) ∧
  (    ∀ v : server, pendingVoteDef v → pendingVoteCand v ≠ v) ∧
  (    ∀ v : server, pendingVoteDef v → pendingVoteTerm v ≤ currentTerm (pendingVoteCand v)) ∧
  (    ∀ (v c1 c2 : server) (T : Int), 0 ≤ T → (((∃ m1 : message, 0 < messages m1 ∧ (mtype m1 = MsgKind.RequestVoteResponse ∧ mvoteGranted m1 = true ∧
              msource m1 = v ∧ mdest m1 = c1) ∧ mterm m1 = T) ∨
            (pcRole c1 ≠ Follower ∧ currentTerm c1 = T ∧ FinSet.mem v (votesGranted c1))) ∨
            (pendingVoteDef v ∧ pendingVoteCand v = c1 ∧ pendingVoteTerm v = T)) →
        (((∃ m2 : message, 0 < messages m2 ∧ (mtype m2 = MsgKind.RequestVoteResponse ∧ mvoteGranted m2 = true ∧
              msource m2 = v ∧ mdest m2 = c2) ∧ mterm m2 = T) ∨
            (pcRole c2 ≠ Follower ∧ currentTerm c2 = T ∧ FinSet.mem v (votesGranted c2))) ∨
            (pendingVoteDef v ∧ pendingVoteCand v = c2 ∧ pendingVoteTerm v = T)) → c1 = c2)) := by
  grind

theorem split_HRInvElectQ :
  (    ∀ e : electionRec, electionHistory e →
        (∃ Q : serverSet, (∀ x : server, FinSet.mem x Q → FinSet.mem x (configAt allServers (eentries e) (lastConfigIndex (eentries e)))) ∧ FinSet.card Q * 2 > FinSet.card (configAt allServers (eentries e) (lastConfigIndex (eentries e))) ∧
          ∀ v : server, FinSet.mem v Q → ((currentTerm v > eterm e ∨ (currentTerm v = eterm e ∧ (votedForDef v ∧ votedFor v = eserver e) ∧ persistedVoteTerm v = eterm e ∧ (persistedVotedForDef v ∧ persistedVotedFor v = eserver e))) ∧
          ∀ c2 : server, (((∃ mv : message, 0 < messages mv ∧ (mtype mv = MsgKind.RequestVoteResponse ∧ mvoteGranted mv = true ∧
              msource mv = v ∧ mdest mv = c2) ∧ mterm mv = eterm e) ∨
            (pcRole c2 ≠ Follower ∧ currentTerm c2 = eterm e ∧ FinSet.mem v (votesGranted c2))) ∨
            (pendingVoteDef v ∧ pendingVoteCand v = c2 ∧ pendingVoteTerm v = eterm e)) → c2 = eserver e)) ∧
        eterm e ≥ 1 ∧ eterm e ≤ currentTerm (eserver e) ∧
        (currentTerm (eserver e) = eterm e → pcRole (eserver e) ≠ Candidate)) ↔
  ((    ∀ e : electionRec, electionHistory e →
        ∃ Q : serverSet, (∀ x : server, FinSet.mem x Q → FinSet.mem x (configAt allServers (eentries e) (lastConfigIndex (eentries e)))) ∧ FinSet.card Q * 2 > FinSet.card (configAt allServers (eentries e) (lastConfigIndex (eentries e))) ∧
          ∀ v : server, FinSet.mem v Q → ((currentTerm v > eterm e ∨ (currentTerm v = eterm e ∧ (votedForDef v ∧ votedFor v = eserver e) ∧ persistedVoteTerm v = eterm e ∧ (persistedVotedForDef v ∧ persistedVotedFor v = eserver e))) ∧
          ∀ c2 : server, (((∃ mv : message, 0 < messages mv ∧ (mtype mv = MsgKind.RequestVoteResponse ∧ mvoteGranted mv = true ∧
              msource mv = v ∧ mdest mv = c2) ∧ mterm mv = eterm e) ∨
            (pcRole c2 ≠ Follower ∧ currentTerm c2 = eterm e ∧ FinSet.mem v (votesGranted c2))) ∨
            (pendingVoteDef v ∧ pendingVoteCand v = c2 ∧ pendingVoteTerm v = eterm e)) → c2 = eserver e)) ∧
  (    ∀ e : electionRec, electionHistory e → eterm e ≥ 1) ∧
  (    ∀ e : electionRec, electionHistory e → eterm e ≤ currentTerm (eserver e)) ∧
  (    ∀ e : electionRec, electionHistory e → currentTerm (eserver e) = eterm e → pcRole (eserver e) ≠ Candidate)) := by
  grind

theorem split_HRInvLeader :
  (    ∀ s : server, pcRole s = Leader →
        (∃ e : electionRec, electionHistory e ∧ eserver e = s ∧ eterm e = currentTerm s) ∧
        (∀ j : server, nextIndex s j ≤ TSeq.len (logs s) + 1 ∧ matchIndex s j ≤ TSeq.len (logs s)) ∧
        (∀ m : message, 0 < messages m →
          (mtype m = MsgKind.AppendEntriesResponse ∧ mdest m = s ∧ mterm m = currentTerm s ∧ msuccess m = true) →
          mmatchIndex m ≤ TSeq.len (logs s)) ∧
        (∀ a : commitRec, commitHistory a → TSeq.len (centries a) > 0 → entryTerm (TSeq.nth (centries a) (TSeq.len (centries a))) = cterm a →
          cterm a = currentTerm s → TSeq.len (centries a) ≤ commitIndex s) ∧
        (∀ p : Int, 1 ≤ p → p ≤ TSeq.len (logs s) →
          (entryKind (TSeq.nth (logs s) p) = EntryKind.ConfigEntry ∧ entryTerm (TSeq.nth (logs s) p) = currentTerm s ∧
            p ≠ latestConfigIndex s) → p ≤ commitIndex s)) ↔
  ((    ∀ s : server, pcRole s = Leader →
        ∃ e : electionRec, electionHistory e ∧ eserver e = s ∧ eterm e = currentTerm s) ∧
  (    ∀ s : server, pcRole s = Leader →
        ∀ j : server, nextIndex s j ≤ TSeq.len (logs s) + 1) ∧
  (    ∀ s : server, pcRole s = Leader →
        ∀ j : server, matchIndex s j ≤ TSeq.len (logs s)) ∧
  (    ∀ s : server, pcRole s = Leader →
        ∀ m : message, 0 < messages m →
          (mtype m = MsgKind.AppendEntriesResponse ∧ mdest m = s ∧ mterm m = currentTerm s ∧ msuccess m = true) →
          mmatchIndex m ≤ TSeq.len (logs s)) ∧
  (    ∀ s : server, pcRole s = Leader →
        ∀ a : commitRec, commitHistory a → TSeq.len (centries a) > 0 → entryTerm (TSeq.nth (centries a) (TSeq.len (centries a))) = cterm a →
          cterm a = currentTerm s → TSeq.len (centries a) ≤ commitIndex s) ∧
  (    ∀ s : server, pcRole s = Leader →
        ∀ p : Int, 1 ≤ p → p ≤ TSeq.len (logs s) →
          (entryKind (TSeq.nth (logs s) p) = EntryKind.ConfigEntry ∧ entryTerm (TSeq.nth (logs s) p) = currentTerm s ∧
            p ≠ latestConfigIndex s) → p ≤ commitIndex s)) := by
  grind

theorem split_HRInvLRef :
  (    ∀ e : electionRec, electionHistory e → currentTerm (eserver e) = eterm e →
        (TSeq.len (eentries e) ≤ TSeq.len (logs (eserver e)) ∧ ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (eentries e) → TSeq.nth (eentries e) j = TSeq.nth (logs (eserver e)) j) ∧
        (∀ j : Int, TSeq.len (eentries e) + 1 ≤ j → j ≤ TSeq.len (logs (eserver e)) → entryTerm (TSeq.nth (logs (eserver e)) j) = eterm e) ∧
        (∀ n : Int, 0 ≤ n → ∀ x : logEntry,
          ((∃ Lx : logSeq, ((∃ sx : server, Lx = logs sx) ∨ (∃ ex : electionRec, electionHistory ex ∧ Lx = eentries ex) ∨
            (∃ cx : commitRec, commitHistory cx ∧ Lx = centries cx)) ∧ 1 ≤ n ∧ n ≤ TSeq.len Lx ∧ TSeq.nth Lx n = x) ∨
          (∃ mx : message, 0 < messages mx ∧ mtype mx = MsgKind.AppendEntriesRequest ∧ ∃ jx : Int, 1 ≤ jx ∧ jx ≤ TSeq.len (mentries mx) ∧
            n = mprevLogIndex mx + jx ∧ TSeq.nth (mentries mx) jx = x)) →
          entryTerm x = eterm e → n ≤ TSeq.len (logs (eserver e))) ∧
        (∀ m : message, 0 < messages m → mtype m = MsgKind.AppendEntriesRequest → mterm m = eterm e →
          mprevLogIndex m + TSeq.len (mentries m) ≤ TSeq.len (logs (eserver e)))) ↔
  ((    ∀ e : electionRec, electionHistory e → currentTerm (eserver e) = eterm e →
        TSeq.len (eentries e) ≤ TSeq.len (logs (eserver e))) ∧
  (    ∀ e : electionRec, electionHistory e → currentTerm (eserver e) = eterm e →
        ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (eentries e) → TSeq.nth (eentries e) j = TSeq.nth (logs (eserver e)) j) ∧
  (    ∀ e : electionRec, electionHistory e → currentTerm (eserver e) = eterm e →
        ∀ j : Int, TSeq.len (eentries e) + 1 ≤ j → j ≤ TSeq.len (logs (eserver e)) → entryTerm (TSeq.nth (logs (eserver e)) j) = eterm e) ∧
  (    ∀ e : electionRec, electionHistory e → currentTerm (eserver e) = eterm e →
        ∀ n : Int, 0 ≤ n → ∀ x : logEntry,
          ((∃ Lx : logSeq, ((∃ sx : server, Lx = logs sx) ∨ (∃ ex : electionRec, electionHistory ex ∧ Lx = eentries ex) ∨
            (∃ cx : commitRec, commitHistory cx ∧ Lx = centries cx)) ∧ 1 ≤ n ∧ n ≤ TSeq.len Lx ∧ TSeq.nth Lx n = x) ∨
          (∃ mx : message, 0 < messages mx ∧ mtype mx = MsgKind.AppendEntriesRequest ∧ ∃ jx : Int, 1 ≤ jx ∧ jx ≤ TSeq.len (mentries mx) ∧
            n = mprevLogIndex mx + jx ∧ TSeq.nth (mentries mx) jx = x)) →
          entryTerm x = eterm e → n ≤ TSeq.len (logs (eserver e))) ∧
  (    ∀ e : electionRec, electionHistory e → currentTerm (eserver e) = eterm e →
        ∀ m : message, 0 < messages m → mtype m = MsgKind.AppendEntriesRequest → mterm m = eterm e →
          mprevLogIndex m + TSeq.len (mentries m) ≤ TSeq.len (logs (eserver e)))) := by
  grind

theorem split_HRInvTermBnd :
  (    (∀ s : server, ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (logs s) → entryTerm (TSeq.nth (logs s) j) ≤ currentTerm s) ∧
      (∀ s : server, pcRole s = Candidate → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (logs s) →
        entryTerm (TSeq.nth (logs s) j) < currentTerm s) ∧
      (∀ e : electionRec, electionHistory e → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (eentries e) →
        entryTerm (TSeq.nth (eentries e) j) < eterm e) ∧
      (∀ c : commitRec, commitHistory c → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (centries c) →
        entryTerm (TSeq.nth (centries c) j) ≤ cterm c)) ↔
  ((    ∀ s : server, ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (logs s) → entryTerm (TSeq.nth (logs s) j) ≤ currentTerm s) ∧
  (    ∀ s : server, pcRole s = Candidate → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (logs s) →
        entryTerm (TSeq.nth (logs s) j) < currentTerm s) ∧
  (    ∀ e : electionRec, electionHistory e → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (eentries e) →
        entryTerm (TSeq.nth (eentries e) j) < eterm e) ∧
  (    ∀ c : commitRec, commitHistory c → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (centries c) →
        entryTerm (TSeq.nth (centries c) j) ≤ cterm c)) := by
  grind

theorem split_HRInvCRec :
  (    (∀ c : commitRec, commitHistory c → ∃ a : commitRec, commitHistory a ∧ TSeq.len (centries a) > 0 ∧ entryTerm (TSeq.nth (centries a) (TSeq.len (centries a))) = cterm a ∧ cterm a ≤ cterm c ∧ centries a = centries c) ∧
      (∀ c : commitRec, commitHistory c → cterm c ≤ currentTerm (cserver c))) ↔
  ((    ∀ c : commitRec, commitHistory c → ∃ a : commitRec, commitHistory a ∧ TSeq.len (centries a) > 0 ∧ entryTerm (TSeq.nth (centries a) (TSeq.len (centries a))) = cterm a ∧ cterm a ≤ cterm c ∧ centries a = centries c) ∧
  (    ∀ c : commitRec, commitHistory c → cterm c ≤ currentTerm (cserver c))) := by
  grind

theorem split_HRInvLC :
  (    ∀ a : commitRec, commitHistory a → TSeq.len (centries a) > 0 → entryTerm (TSeq.nth (centries a) (TSeq.len (centries a))) = cterm a →
        ∀ e : electionRec, electionHistory e → cterm a < eterm e →
        (TSeq.len (centries a) ≤ TSeq.len (eentries e) ∧ ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (centries a) → TSeq.nth (centries a) j = TSeq.nth (eentries e) j)) ↔
  ((    ∀ a : commitRec, commitHistory a → TSeq.len (centries a) > 0 → entryTerm (TSeq.nth (centries a) (TSeq.len (centries a))) = cterm a →
        ∀ e : electionRec, electionHistory e → cterm a < eterm e →
        TSeq.len (centries a) ≤ TSeq.len (eentries e)) ∧
  (    ∀ a : commitRec, commitHistory a → TSeq.len (centries a) > 0 → entryTerm (TSeq.nth (centries a) (TSeq.len (centries a))) = cterm a →
        ∀ e : electionRec, electionHistory e → cterm a < eterm e →
        ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (centries a) → TSeq.nth (centries a) j = TSeq.nth (eentries e) j)) := by
  grind

theorem split_HRInvCEP :
  (    ∀ c : commitRec, commitHistory c → (TSeq.len (centries c) ≤ TSeq.len (logs (cserver c)) ∧ ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (centries c) → TSeq.nth (centries c) j = TSeq.nth (logs (cserver c)) j)) ↔
  ((    ∀ c : commitRec, commitHistory c → TSeq.len (centries c) ≤ TSeq.len (logs (cserver c))) ∧
  (    ∀ c : commitRec, commitHistory c → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (centries c) → TSeq.nth (centries c) j = TSeq.nth (logs (cserver c)) j)) := by
  grind

theorem split_HRInvAck :
  (    ∀ l : server, ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs l) →
        (pcRole l = Leader ∧ 1 ≤ k ∧ k ≤ TSeq.len (logs l) ∧ entryTerm (TSeq.nth (logs l) k) = currentTerm l) →
        (∀ v : server, (matchIndex l v ≥ k ∨ ∃ m : message, 0 < messages m ∧ mtype m = MsgKind.AppendEntriesResponse ∧
            msubtype m = SubKind.Replicate ∧ msuccess m = true ∧ msource m = v ∧ mdest m = l ∧
            mterm m = currentTerm l ∧ mmatchIndex m ≥ k) →
          currentTerm v ≥ currentTerm l ∧
          ((k ≤ TSeq.len (logs v) ∧ ∀ j : Int, 1 ≤ j → j ≤ k → TSeq.nth (logs v) j = TSeq.nth (logs l) j) ∨ ∃ e : electionRec, electionHistory e ∧ currentTerm l < eterm e ∧ eterm e ≤ currentTerm v ∧ ¬ (k ≤ TSeq.len (eentries e) ∧ ∀ j : Int, 1 ≤ j → j ≤ k → TSeq.nth (eentries e) j = TSeq.nth (logs l) j))) ∧
        (∀ c : server, (pcRole c = Candidate ∧ currentTerm c > currentTerm l) →
          ∀ v : server, (matchIndex l v ≥ k ∨ ∃ m : message, 0 < messages m ∧ mtype m = MsgKind.AppendEntriesResponse ∧
            msubtype m = SubKind.Replicate ∧ msuccess m = true ∧ msource m = v ∧ mdest m = l ∧
            mterm m = currentTerm l ∧ mmatchIndex m ≥ k) → (((∃ mv : message, 0 < messages mv ∧ (mtype mv = MsgKind.RequestVoteResponse ∧ mvoteGranted mv = true ∧
              msource mv = v ∧ mdest mv = c) ∧ mterm mv = currentTerm c) ∨
            (pcRole c ≠ Follower ∧ currentTerm c = currentTerm c ∧ FinSet.mem v (votesGranted c))) ∨
            (pendingVoteDef v ∧ pendingVoteCand v = c ∧ pendingVoteTerm v = currentTerm c)) →
            (k ≤ TSeq.len (logs c) ∧ ∀ j : Int, 1 ≤ j → j ≤ k → TSeq.nth (logs c) j = TSeq.nth (logs l) j) ∨ ∃ e : electionRec, electionHistory e ∧ currentTerm l < eterm e ∧ eterm e ≤ currentTerm c ∧ ¬ (k ≤ TSeq.len (eentries e) ∧ ∀ j : Int, 1 ≤ j → j ≤ k → TSeq.nth (eentries e) j = TSeq.nth (logs l) j)) ∧
        (∀ e : electionRec, electionHistory e → (eterm e > currentTerm l ∧ ¬ (k ≤ TSeq.len (eentries e) ∧ ∀ j : Int, 1 ≤ j → j ≤ k → TSeq.nth (eentries e) j = TSeq.nth (logs l) j)) →
          (∃ e2 : electionRec, electionHistory e2 ∧ currentTerm l < eterm e2 ∧ eterm e2 < eterm e ∧ ¬ (k ≤ TSeq.len (eentries e2) ∧ ∀ j2 : Int, 1 ≤ j2 → j2 ≤ k → TSeq.nth (eentries e2) j2 = TSeq.nth (logs l) j2)) ∨
          (∃ Q : serverSet, (∀ x : server, FinSet.mem x Q → FinSet.mem x (configAt allServers (eentries e) (lastConfigIndex (eentries e)))) ∧ FinSet.card Q * 2 > FinSet.card (configAt allServers (eentries e) (lastConfigIndex (eentries e))) ∧
            ∀ v : server, FinSet.mem v Q → currentTerm v > currentTerm l ∧ ¬ (matchIndex l v ≥ k ∨ ∃ m : message, 0 < messages m ∧ mtype m = MsgKind.AppendEntriesResponse ∧
            msubtype m = SubKind.Replicate ∧ msuccess m = true ∧ msource m = v ∧ mdest m = l ∧
            mterm m = currentTerm l ∧ mmatchIndex m ≥ k)))) ↔
  ((    ∀ l : server, ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs l) →
        (pcRole l = Leader ∧ 1 ≤ k ∧ k ≤ TSeq.len (logs l) ∧ entryTerm (TSeq.nth (logs l) k) = currentTerm l) →
        ∀ v : server, (matchIndex l v ≥ k ∨ ∃ m : message, 0 < messages m ∧ mtype m = MsgKind.AppendEntriesResponse ∧
            msubtype m = SubKind.Replicate ∧ msuccess m = true ∧ msource m = v ∧ mdest m = l ∧
            mterm m = currentTerm l ∧ mmatchIndex m ≥ k) → currentTerm v ≥ currentTerm l) ∧
  (    ∀ l : server, ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs l) →
        (pcRole l = Leader ∧ 1 ≤ k ∧ k ≤ TSeq.len (logs l) ∧ entryTerm (TSeq.nth (logs l) k) = currentTerm l) →
        ∀ v : server, (matchIndex l v ≥ k ∨ ∃ m : message, 0 < messages m ∧ mtype m = MsgKind.AppendEntriesResponse ∧
            msubtype m = SubKind.Replicate ∧ msuccess m = true ∧ msource m = v ∧ mdest m = l ∧
            mterm m = currentTerm l ∧ mmatchIndex m ≥ k) →
          (k ≤ TSeq.len (logs v) ∧ ∀ j : Int, 1 ≤ j → j ≤ k → TSeq.nth (logs v) j = TSeq.nth (logs l) j) ∨ ∃ e : electionRec, electionHistory e ∧ currentTerm l < eterm e ∧ eterm e ≤ currentTerm v ∧ ¬ (k ≤ TSeq.len (eentries e) ∧ ∀ j : Int, 1 ≤ j → j ≤ k → TSeq.nth (eentries e) j = TSeq.nth (logs l) j)) ∧
  (    ∀ l : server, ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs l) →
        (pcRole l = Leader ∧ 1 ≤ k ∧ k ≤ TSeq.len (logs l) ∧ entryTerm (TSeq.nth (logs l) k) = currentTerm l) →
        ∀ c : server, (pcRole c = Candidate ∧ currentTerm c > currentTerm l) →
          ∀ v : server, (matchIndex l v ≥ k ∨ ∃ m : message, 0 < messages m ∧ mtype m = MsgKind.AppendEntriesResponse ∧
            msubtype m = SubKind.Replicate ∧ msuccess m = true ∧ msource m = v ∧ mdest m = l ∧
            mterm m = currentTerm l ∧ mmatchIndex m ≥ k) → (((∃ mv : message, 0 < messages mv ∧ (mtype mv = MsgKind.RequestVoteResponse ∧ mvoteGranted mv = true ∧
              msource mv = v ∧ mdest mv = c) ∧ mterm mv = currentTerm c) ∨
            (pcRole c ≠ Follower ∧ currentTerm c = currentTerm c ∧ FinSet.mem v (votesGranted c))) ∨
            (pendingVoteDef v ∧ pendingVoteCand v = c ∧ pendingVoteTerm v = currentTerm c)) →
            (k ≤ TSeq.len (logs c) ∧ ∀ j : Int, 1 ≤ j → j ≤ k → TSeq.nth (logs c) j = TSeq.nth (logs l) j) ∨ ∃ e : electionRec, electionHistory e ∧ currentTerm l < eterm e ∧ eterm e ≤ currentTerm c ∧ ¬ (k ≤ TSeq.len (eentries e) ∧ ∀ j : Int, 1 ≤ j → j ≤ k → TSeq.nth (eentries e) j = TSeq.nth (logs l) j)) ∧
  (    ∀ l : server, ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs l) →
        (pcRole l = Leader ∧ 1 ≤ k ∧ k ≤ TSeq.len (logs l) ∧ entryTerm (TSeq.nth (logs l) k) = currentTerm l) →
        ∀ e : electionRec, electionHistory e → (eterm e > currentTerm l ∧ ¬ (k ≤ TSeq.len (eentries e) ∧ ∀ j : Int, 1 ≤ j → j ≤ k → TSeq.nth (eentries e) j = TSeq.nth (logs l) j)) →
          (∃ e2 : electionRec, electionHistory e2 ∧ currentTerm l < eterm e2 ∧ eterm e2 < eterm e ∧ ¬ (k ≤ TSeq.len (eentries e2) ∧ ∀ j2 : Int, 1 ≤ j2 → j2 ≤ k → TSeq.nth (eentries e2) j2 = TSeq.nth (logs l) j2)) ∨
          (∃ Q : serverSet, (∀ x : server, FinSet.mem x Q → FinSet.mem x (configAt allServers (eentries e) (lastConfigIndex (eentries e)))) ∧ FinSet.card Q * 2 > FinSet.card (configAt allServers (eentries e) (lastConfigIndex (eentries e))) ∧
            ∀ v : server, FinSet.mem v Q → currentTerm v > currentTerm l ∧ ¬ (matchIndex l v ≥ k ∨ ∃ m : message, 0 < messages m ∧ mtype m = MsgKind.AppendEntriesResponse ∧
            msubtype m = SubKind.Replicate ∧ msuccess m = true ∧ msource m = v ∧ mdest m = l ∧
            mterm m = currentTerm l ∧ mmatchIndex m ≥ k)))) := by
  grind

theorem split_HRInvCfgS :
  (    ∀ s : server, latestConfig s = configAt allServers (logs s) (lastConfigIndex (logs s)) ∧ latestConfigIndex s = lastConfigIndex (logs s)) ↔
  ((    ∀ s : server, latestConfig s = configAt allServers (logs s) (lastConfigIndex (logs s))) ∧
  (    ∀ s : server, latestConfigIndex s = lastConfigIndex (logs s))) := by
  grind

theorem split_HRCfgInv :
  (    ∀ i : server,
        committedConfigIndex i ≤ latestConfigIndex i ∧
        latestConfigIndex i ≤ TSeq.len (logs i) ∧
        (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs i) →
          (entryKind (TSeq.nth (logs i) k) = EntryKind.ConfigEntry ∧ k > maxI (commitIndex i) (committedConfigIndex i)) →
          k = latestConfigIndex i)) ↔
  ((    ∀ i : server, committedConfigIndex i ≤ latestConfigIndex i) ∧
  (    ∀ i : server, latestConfigIndex i ≤ TSeq.len (logs i)) ∧
  (    ∀ i : server,
        ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs i) →
          (entryKind (TSeq.nth (logs i) k) = EntryKind.ConfigEntry ∧ k > maxI (commitIndex i) (committedConfigIndex i)) →
          k = latestConfigIndex i)) := by
  grind

/-! The model's own invariant `NumericDomains` (HashicorpRaft.lean) follows from the given
clauses in one state, as the given-invariant gate requires a `derive` of it. Hypotheses: the
given clauses it needs, text copied verbatim; conclusion: its body, text copied verbatim. -/
variable (nilServer : server)

theorem given_implies_NumericDomains
    (h_HRTypeOK_currentTerm :
      ∀ s : server, 0 ≤ currentTerm s)
    (h_HRTypeOK_log_term :
      ∀ s : server, ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs s) → 0 ≤ entryTerm (TSeq.nth (logs s) k))
    (h_HRTypeOK_commitIndex :
      ∀ s : server, 0 ≤ commitIndex s)
    (h_HRTypeOK_nextIndex :
      ∀ s t : server, 1 ≤ nextIndex s t)
    (h_HRTypeOK_matchIndex :
      ∀ s t : server, 0 ≤ matchIndex s t)
    (h_HRTypeOK_messages :
      ∀ m : message, 0 < messages m →
      (mtype m = MsgKind.RequestVoteRequest ∧ 0 ≤ mterm m ∧ 0 ≤ mlastLogTerm m ∧ 0 ≤ mlastLogIndex m ∧
        msubtype m = SubKind.NoSub ∧ mvoteGranted m = false ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧
        mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ msuccess m = false ∧ mmatchIndex m = 0) ∨
      (mtype m = MsgKind.RequestVoteResponse ∧ 0 ≤ mterm m ∧
        msubtype m = SubKind.NoSub ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧
        mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ msuccess m = false ∧ mmatchIndex m = 0) ∨
      (mtype m = MsgKind.AppendEntriesRequest ∧ (msubtype m = SubKind.Replicate ∨ msubtype m = SubKind.Heartbeat) ∧ 0 ≤ mterm m ∧
        0 ≤ mprevLogIndex m ∧ 0 ≤ mprevLogTerm m ∧
        (∀ j : Int, 1 ≤ j → j ≤ TSeq.len (mentries m) → 0 ≤ entryTerm (TSeq.nth (mentries m) j) ∧ (isValue (entryValue (TSeq.nth (mentries m) j)) ∨ entryValue (TSeq.nth (mentries m) j) = NilValue)) ∧
        0 ≤ mcommitIndex m ∧
        mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mvoteGranted m = false ∧ msuccess m = false ∧ mmatchIndex m = 0) ∨
      (mtype m = MsgKind.AppendEntriesResponse ∧ (msubtype m = SubKind.Replicate ∨ msubtype m = SubKind.Heartbeat) ∧ 0 ≤ mterm m ∧ 0 ≤ mmatchIndex m ∧
        mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mvoteGranted m = false ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧
        mentries m = TSeq.empty ∧ mcommitIndex m = 0))
    (h_HRTypeOK_messages_bag :
      ∀ m : message, 0 ≤ messages m)
    (h_HRTypeOK_committedConfigIndex :
      ∀ s : server, 0 ≤ committedConfigIndex s)
    (h_HRTypeOK_latestConfigIndex :
      ∀ s : server, 0 ≤ latestConfigIndex s)
    (h_HRTypeOK_persistedTerm :
      ∀ s : server, 0 ≤ persistedTerm s)
    (h_HRTypeOK_persistedVoteTerm :
      ∀ s : server, 0 ≤ persistedVoteTerm s)
    (h_HRTypeOK_pendingVote :
      ∀ s : server, (pendingVoteDef s ∧ 0 ≤ pendingVoteTerm s) ∨
    (¬ pendingVoteDef s ∧ pendingVoteCand s = nilServer ∧ pendingVoteTerm s = 0))
    (h_HRInvHist_election_term :
      ∀ e : electionRec, electionHistory e → 0 ≤ eterm e)
    (h_HRInvHist_commit_term :
      ∀ c : commitRec, commitHistory c → 0 ≤ cterm c) :
  (∀ s, 0 ≤ currentTerm s ∧ 0 ≤ commitIndex s ∧ 0 ≤ persistedTerm s ∧
    0 ≤ persistedVoteTerm s ∧ 0 ≤ pendingVoteTerm s ∧
    0 ≤ committedConfigIndex s ∧ 0 ≤ latestConfigIndex s) ∧
  (∀ s t, 0 ≤ nextIndex s t ∧ 0 ≤ matchIndex s t) ∧
  (∀ m, 0 ≤ messages m) ∧
  (∀ m, 0 < messages m → 0 ≤ (mterm m) ∧ 0 ≤ (mlastLogTerm m) ∧
    0 ≤ (mlastLogIndex m) ∧ 0 ≤ (mprevLogTerm m) ∧ 0 ≤ (mcommitIndex m) ∧ 0 ≤ (mmatchIndex m)) ∧
  (∀ s (k : Int), 1 ≤ k → k ≤ TSeq.len (logs s) → 0 ≤ (entryTerm (TSeq.nth (logs s) k))) ∧
  (∀ e, electionHistory e → 0 ≤ (eterm e)) ∧
  (∀ c, commitHistory c → 0 ≤ (cterm c)) := by
  grind
