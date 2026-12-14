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
inductive SubKind | App | Heartbeat | Snapshot | NoSub
inductive role | Follower | Candidate | Leader
open role

structure Entry where
  term : Int
  kind : EntryKind
  val : Int

variable {server serverSet logSeq message commitRec electionRec : Type}
variable [FinSet server serverSet] [TSeq Entry logSeq]
variable (initServer : serverSet) (nilServer : server)
variable (isPrefixSeq : logSeq → logSeq → Prop) (lastTermOf : logSeq → Int)
variable (mtype : message → MsgKind) (msubtype : message → SubKind) (mterm mlastLogTerm mlastLogIndex : message → Int)
variable (mvoteGranted msuccess : message → Bool) (mprevLogIndex mprevLogTerm mcommitIndex mmatchIndex : message → Int)
variable (mentries : message → logSeq) (msource mdest : message → server)
variable (cserver : commitRec → server) (cterm : commitRec → Int) (centries : commitRec → logSeq)
variable (eserver : electionRec → server) (eterm : electionRec → Int) (eentries : electionRec → logSeq)
variable (messages pendingMessages : message → Int)
variable (currentTerm : server → Int) (pcRole : server → role) (votedFor : server → server) (votedForDef : server → Prop)
variable (logs : server → logSeq) (commitIndex : server → Int) (votesResponded votesGranted : server → serverSet)
variable (matchIndex : server → server → Int) (pendingConfChangeIndex : server → Int)
variable (configJoint1 configJoint2 configLearners : server → serverSet) (reconfigCount : Int)
variable (durTerm : server → Int) (durVotedFor : server → server) (durVotedForDef : server → Prop)
variable (durLogLen : server → Int) (durLogEntries : server → logSeq) (durCommitIndex : server → Int)
variable (durJoint1 durJoint2 durLearners : server → serverSet)
variable (commitHistory : commitRec → Prop) (electionHistory : electionRec → Prop)

theorem split_HTypeOK_messages :
  ((∀ m, 0 ≤ messages m) ∧ (∀ m, 0 < messages m →
    (mtype m = MsgKind.RequestVoteRequest ∧ msubtype m = SubKind.NoSub ∧ 0 ≤ mterm m ∧ 0 ≤ mlastLogTerm m ∧ 0 ≤ mlastLogIndex m ∧ mvoteGranted m = false ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.RequestVoteResponse ∧ msubtype m = SubKind.NoSub ∧ 0 ≤ mterm m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.AppendEntriesRequest ∧ (msubtype m = SubKind.App ∨ msubtype m = SubKind.Heartbeat ∨ msubtype m = SubKind.Snapshot) ∧ 0 ≤ mterm m ∧ 0 ≤ mprevLogIndex m ∧ 0 ≤ mprevLogTerm m ∧ (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (mentries m) → ((TSeq.nth (mentries m) k).kind = EntryKind.ValueEntry ∧ (TSeq.nth (mentries m) k).val = 0 ∧ 0 ≤ (TSeq.nth (mentries m) k).term)) ∧ 0 ≤ mcommitIndex m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mvoteGranted m = false ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.AppendEntriesResponse ∧ (msubtype m = SubKind.App ∨ msubtype m = SubKind.Heartbeat ∨ msubtype m = SubKind.Snapshot) ∧ 0 ≤ mterm m ∧ 0 ≤ mmatchIndex m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mvoteGranted m = false ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer))) ↔
  ((∀ m, 0 ≤ messages m) ∧ (∀ m, 0 < messages m →
    (mtype m = MsgKind.RequestVoteRequest ∧ msubtype m = SubKind.NoSub ∧ 0 ≤ mterm m ∧ 0 ≤ mlastLogTerm m ∧ 0 ≤ mlastLogIndex m ∧ mvoteGranted m = false ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.RequestVoteResponse ∧ msubtype m = SubKind.NoSub ∧ 0 ≤ mterm m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.AppendEntriesRequest ∧ (msubtype m = SubKind.App ∨ msubtype m = SubKind.Heartbeat ∨ msubtype m = SubKind.Snapshot) ∧ 0 ≤ mterm m ∧ 0 ≤ mprevLogIndex m ∧ 0 ≤ mprevLogTerm m ∧ (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (mentries m) → ((TSeq.nth (mentries m) k).kind = EntryKind.ValueEntry ∧ (TSeq.nth (mentries m) k).val = 0 ∧ 0 ≤ (TSeq.nth (mentries m) k).term)) ∧ 0 ≤ mcommitIndex m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mvoteGranted m = false ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.AppendEntriesResponse ∧ (msubtype m = SubKind.App ∨ msubtype m = SubKind.Heartbeat ∨ msubtype m = SubKind.Snapshot) ∧ 0 ≤ mterm m ∧ 0 ≤ mmatchIndex m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mvoteGranted m = false ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer))) := by
  grind

theorem split_HTypeOK_pendingMessages :
  ((∀ m, 0 ≤ pendingMessages m) ∧ (∀ m, 0 < pendingMessages m →
    (mtype m = MsgKind.RequestVoteRequest ∧ msubtype m = SubKind.NoSub ∧ 0 ≤ mterm m ∧ 0 ≤ mlastLogTerm m ∧ 0 ≤ mlastLogIndex m ∧ mvoteGranted m = false ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.RequestVoteResponse ∧ msubtype m = SubKind.NoSub ∧ 0 ≤ mterm m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.AppendEntriesRequest ∧ (msubtype m = SubKind.App ∨ msubtype m = SubKind.Heartbeat ∨ msubtype m = SubKind.Snapshot) ∧ 0 ≤ mterm m ∧ 0 ≤ mprevLogIndex m ∧ 0 ≤ mprevLogTerm m ∧ (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (mentries m) → ((TSeq.nth (mentries m) k).kind = EntryKind.ValueEntry ∧ (TSeq.nth (mentries m) k).val = 0 ∧ 0 ≤ (TSeq.nth (mentries m) k).term)) ∧ 0 ≤ mcommitIndex m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mvoteGranted m = false ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.AppendEntriesResponse ∧ (msubtype m = SubKind.App ∨ msubtype m = SubKind.Heartbeat ∨ msubtype m = SubKind.Snapshot) ∧ 0 ≤ mterm m ∧ 0 ≤ mmatchIndex m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mvoteGranted m = false ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer))) ↔
  ((∀ m, 0 ≤ pendingMessages m) ∧ (∀ m, 0 < pendingMessages m →
    (mtype m = MsgKind.RequestVoteRequest ∧ msubtype m = SubKind.NoSub ∧ 0 ≤ mterm m ∧ 0 ≤ mlastLogTerm m ∧ 0 ≤ mlastLogIndex m ∧ mvoteGranted m = false ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.RequestVoteResponse ∧ msubtype m = SubKind.NoSub ∧ 0 ≤ mterm m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.AppendEntriesRequest ∧ (msubtype m = SubKind.App ∨ msubtype m = SubKind.Heartbeat ∨ msubtype m = SubKind.Snapshot) ∧ 0 ≤ mterm m ∧ 0 ≤ mprevLogIndex m ∧ 0 ≤ mprevLogTerm m ∧ (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (mentries m) → ((TSeq.nth (mentries m) k).kind = EntryKind.ValueEntry ∧ (TSeq.nth (mentries m) k).val = 0 ∧ 0 ≤ (TSeq.nth (mentries m) k).term)) ∧ 0 ≤ mcommitIndex m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mvoteGranted m = false ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.AppendEntriesResponse ∧ (msubtype m = SubKind.App ∨ msubtype m = SubKind.Heartbeat ∨ msubtype m = SubKind.Snapshot) ∧ 0 ≤ mterm m ∧ 0 ≤ mmatchIndex m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mvoteGranted m = false ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer))) := by
  grind

theorem split_HTypeOK_config :
  (∀ i, (configJoint1 i = initServer) ∧ (configJoint2 i = FinSet.empty) ∧ (configLearners i = FinSet.empty)) ↔
  ((∀ i, configJoint1 i = initServer) ∧ (∀ i, configJoint2 i = FinSet.empty) ∧ (∀ i, configLearners i = FinSet.empty)) := by
  grind

theorem split_HTypeOK_durableState :
  (∀ i, (0 ≤ durTerm i) ∧ ((¬ durVotedForDef i → durVotedFor i = nilServer)) ∧ (0 ≤ durLogLen i) ∧ ((∀ k : Int, 1 ≤ k → k ≤ TSeq.len (durLogEntries i) → ((TSeq.nth (durLogEntries i) k).kind = EntryKind.ValueEntry ∧ (TSeq.nth (durLogEntries i) k).val = 0 ∧ 0 ≤ (TSeq.nth (durLogEntries i) k).term))) ∧ (0 ≤ durCommitIndex i) ∧ (durJoint1 i = initServer) ∧ (durJoint2 i = FinSet.empty) ∧ (durLearners i = FinSet.empty)) ↔
  ((∀ i, 0 ≤ durTerm i) ∧ (∀ i, (¬ durVotedForDef i → durVotedFor i = nilServer)) ∧ (∀ i, 0 ≤ durLogLen i) ∧ (∀ i, (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (durLogEntries i) → ((TSeq.nth (durLogEntries i) k).kind = EntryKind.ValueEntry ∧ (TSeq.nth (durLogEntries i) k).val = 0 ∧ 0 ≤ (TSeq.nth (durLogEntries i) k).term))) ∧ (∀ i, 0 ≤ durCommitIndex i) ∧ (∀ i, durJoint1 i = initServer) ∧ (∀ i, durJoint2 i = FinSet.empty) ∧ (∀ i, durLearners i = FinSet.empty)) := by
  grind

theorem split_HTypeOK_electionHistory :
  (∀ e, electionHistory e → (0 ≤ eterm e) ∧ ((∀ k : Int, 1 ≤ k → k ≤ TSeq.len (eentries e) → ((TSeq.nth (eentries e) k).kind = EntryKind.ValueEntry ∧ (TSeq.nth (eentries e) k).val = 0 ∧ 0 ≤ (TSeq.nth (eentries e) k).term)))) ↔
  ((∀ e, electionHistory e → 0 ≤ eterm e) ∧ (∀ e, electionHistory e → (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (eentries e) → ((TSeq.nth (eentries e) k).kind = EntryKind.ValueEntry ∧ (TSeq.nth (eentries e) k).val = 0 ∧ 0 ≤ (TSeq.nth (eentries e) k).term)))) := by
  grind

theorem split_HIDur_vote :
  (∀ i, (durTerm i = currentTerm i ∧ durVotedForDef i) → (votedForDef i) ∧ (votedFor i = durVotedFor i)) ↔
  ((∀ i, (durTerm i = currentTerm i ∧ durVotedForDef i) → votedForDef i) ∧ (∀ i, (durTerm i = currentTerm i ∧ durVotedForDef i) → votedFor i = durVotedFor i)) := by
  grind

theorem split_HIRole_self :
  (∀ i, (pcRole i = Candidate ∨ pcRole i = Leader) → (FinSet.mem i initServer) ∧ (votedForDef i) ∧ (votedFor i = i)) ↔
  ((∀ i, (pcRole i = Candidate ∨ pcRole i = Leader) → FinSet.mem i initServer) ∧ (∀ i, (pcRole i = Candidate ∨ pcRole i = Leader) → votedForDef i) ∧ (∀ i, (pcRole i = Candidate ∨ pcRole i = Leader) → votedFor i = i)) := by
  grind

theorem split_HIRole_cand :
  (∀ i, (pcRole i = Candidate ∧ durTerm i = currentTerm i) → (durLogEntries i = logs i) ∧ (durVotedForDef i) ∧ (durVotedFor i = i)) ↔
  ((∀ i, (pcRole i = Candidate ∧ durTerm i = currentTerm i) → durLogEntries i = logs i) ∧ (∀ i, (pcRole i = Candidate ∧ durTerm i = currentTerm i) → durVotedForDef i) ∧ (∀ i, (pcRole i = Candidate ∧ durTerm i = currentTerm i) → durVotedFor i = i)) := by
  grind

theorem split_HIElec_rec :
  (∀ e, electionHistory e → (durTerm (eserver e) ≥ eterm e) ∧ ((pcRole (eserver e) = Candidate → currentTerm (eserver e) > eterm e)) ∧ ((∃ Q : serverSet, (∀ s, FinSet.mem s Q → FinSet.mem s initServer) ∧ FinSet.card Q * 2 > FinSet.card initServer ∧ ∀ v, FinSet.mem v Q → durTerm v ≥ eterm e)) ∧ ((∀ c, c ≠ eserver e → ¬ (∃ Q : serverSet, (∀ s, FinSet.mem s Q → FinSet.mem s initServer) ∧ FinSet.card Q * 2 > FinSet.card initServer ∧ ∀ v, FinSet.mem v Q → (((∃ m, (0 < messages m ∨ 0 < pendingMessages m) ∧ (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) ∧ msource m = v ∧ mdest m = c ∧ mterm m = eterm e) ∨ ((pcRole c = Candidate ∨ pcRole c = Leader) ∧ currentTerm c = eterm e ∧ FinSet.mem v (votesGranted c))) ∨ (currentTerm v < eterm e ∨ (currentTerm v = eterm e ∧ (¬ votedForDef v ∨ votedFor v = c)) ∨ durTerm v < eterm e ∨ (durTerm v = eterm e ∧ (¬ durVotedForDef v ∨ durVotedFor v = c)))))))) ↔
  ((∀ e, electionHistory e → durTerm (eserver e) ≥ eterm e) ∧ (∀ e, electionHistory e → (pcRole (eserver e) = Candidate → currentTerm (eserver e) > eterm e)) ∧ (∀ e, electionHistory e → (∃ Q : serverSet, (∀ s, FinSet.mem s Q → FinSet.mem s initServer) ∧ FinSet.card Q * 2 > FinSet.card initServer ∧ ∀ v, FinSet.mem v Q → durTerm v ≥ eterm e)) ∧ (∀ e, electionHistory e → (∀ c, c ≠ eserver e → ¬ (∃ Q : serverSet, (∀ s, FinSet.mem s Q → FinSet.mem s initServer) ∧ FinSet.card Q * 2 > FinSet.card initServer ∧ ∀ v, FinSet.mem v Q → (((∃ m, (0 < messages m ∨ 0 < pendingMessages m) ∧ (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) ∧ msource m = v ∧ mdest m = c ∧ mterm m = eterm e) ∨ ((pcRole c = Candidate ∨ pcRole c = Leader) ∧ currentTerm c = eterm e ∧ FinSet.mem v (votesGranted c))) ∨ (currentTerm v < eterm e ∨ (currentTerm v = eterm e ∧ (¬ votedForDef v ∨ votedFor v = c)) ∨ durTerm v < eterm e ∨ (durTerm v = eterm e ∧ (¬ durVotedForDef v ∨ durVotedFor v = c)))))))) := by
  grind

theorem split_HIBTerm :
  (∀ s, (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs s) → (TSeq.nth (logs s) k).term ≤ currentTerm s) ∧ (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (durLogEntries s) → (TSeq.nth (durLogEntries s) k).term ≤ durTerm s)) ↔
  ((∀ s, ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs s) → (TSeq.nth (logs s) k).term ≤ currentTerm s) ∧ (∀ s, ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (durLogEntries s) → (TSeq.nth (durLogEntries s) k).term ≤ durTerm s)) := by
  grind

theorem split_HIBMax :
  (∀ s, pcRole s = Leader → ((∀ x, ∀ n : Int, 1 ≤ n → n ≤ TSeq.len (logs x) → (TSeq.nth (logs x) n).term = currentTerm s → n ≤ TSeq.len (logs s))) ∧ ((∀ x, ∀ n : Int, 1 ≤ n → n ≤ TSeq.len (durLogEntries x) → (TSeq.nth (durLogEntries x) n).term = currentTerm s → n ≤ TSeq.len (logs s))) ∧ ((∀ e0, electionHistory e0 → ∀ n : Int, 1 ≤ n → n ≤ TSeq.len (eentries e0) → (TSeq.nth (eentries e0) n).term = currentTerm s → n ≤ TSeq.len (logs s))) ∧ ((∀ m, (0 < messages m ∨ 0 < pendingMessages m) → (mtype m = MsgKind.AppendEntriesRequest ∧ mterm m = currentTerm s) → mprevLogIndex m + TSeq.len (mentries m) ≤ TSeq.len (logs s)))) ↔
  ((∀ s, pcRole s = Leader → (∀ x, ∀ n : Int, 1 ≤ n → n ≤ TSeq.len (logs x) → (TSeq.nth (logs x) n).term = currentTerm s → n ≤ TSeq.len (logs s))) ∧ (∀ s, pcRole s = Leader → (∀ x, ∀ n : Int, 1 ≤ n → n ≤ TSeq.len (durLogEntries x) → (TSeq.nth (durLogEntries x) n).term = currentTerm s → n ≤ TSeq.len (logs s))) ∧ (∀ s, pcRole s = Leader → (∀ e0, electionHistory e0 → ∀ n : Int, 1 ≤ n → n ≤ TSeq.len (eentries e0) → (TSeq.nth (eentries e0) n).term = currentTerm s → n ≤ TSeq.len (logs s))) ∧ (∀ s, pcRole s = Leader → (∀ m, (0 < messages m ∨ 0 < pendingMessages m) → (mtype m = MsgKind.AppendEntriesRequest ∧ mterm m = currentTerm s) → mprevLogIndex m + TSeq.len (mentries m) ≤ TSeq.len (logs s)))) := by
  grind

theorem split_HICH :
  (∀ c, commitHistory c → (0 ≤ cterm c) ∧ ((∀ k : Int, 1 ≤ k → k ≤ TSeq.len (centries c) → ((TSeq.nth (centries c) k).kind = EntryKind.ValueEntry ∧ (TSeq.nth (centries c) k).val = 0 ∧ 0 ≤ (TSeq.nth (centries c) k).term)))) ↔
  ((∀ c, commitHistory c → 0 ≤ cterm c) ∧ (∀ c, commitHistory c → (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (centries c) → ((TSeq.nth (centries c) k).kind = EntryKind.ValueEntry ∧ (TSeq.nth (centries c) k).val = 0 ∧ 0 ≤ (TSeq.nth (centries c) k).term)))) := by
  grind

theorem split_HIK :
  (∀ v, ∀ t n : Int, 0 ≤ t → 0 ≤ n → ((((∃ l, pcRole l = Leader ∧ currentTerm l = t ∧ matchIndex l v ≥ n) ∨ (∃ m, 0 < messages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (0 < messages m ∨ 0 < pendingMessages m) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = t ∧ mcommitIndex m ≥ n))) ∨ (∃ m, 0 < pendingMessages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n))) ∧ n ≥ 1) →
    (t ≤ currentTerm v) ∧ ((∃ e, electionHistory e ∧ eterm e = t)) ∧ ((∀ et, electionHistory et → eterm et = t → ((n ≤ TSeq.len (logs v) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (logs v) k) ∨ (∃ e2, electionHistory e2 ∧ eterm et < eterm e2 ∧ eterm e2 ≤ currentTerm v ∧ ¬ (n ≤ TSeq.len (eentries e2) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (eentries e2) k)))))) ↔
  ((∀ v, ∀ t n : Int, 0 ≤ t → 0 ≤ n → ((((∃ l, pcRole l = Leader ∧ currentTerm l = t ∧ matchIndex l v ≥ n) ∨ (∃ m, 0 < messages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (0 < messages m ∨ 0 < pendingMessages m) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = t ∧ mcommitIndex m ≥ n))) ∨ (∃ m, 0 < pendingMessages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n))) ∧ n ≥ 1) →
    t ≤ currentTerm v) ∧ (∀ v, ∀ t n : Int, 0 ≤ t → 0 ≤ n → ((((∃ l, pcRole l = Leader ∧ currentTerm l = t ∧ matchIndex l v ≥ n) ∨ (∃ m, 0 < messages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (0 < messages m ∨ 0 < pendingMessages m) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = t ∧ mcommitIndex m ≥ n))) ∨ (∃ m, 0 < pendingMessages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n))) ∧ n ≥ 1) →
    (∃ e, electionHistory e ∧ eterm e = t)) ∧ (∀ v, ∀ t n : Int, 0 ≤ t → 0 ≤ n → ((((∃ l, pcRole l = Leader ∧ currentTerm l = t ∧ matchIndex l v ≥ n) ∨ (∃ m, 0 < messages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (0 < messages m ∨ 0 < pendingMessages m) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = t ∧ mcommitIndex m ≥ n))) ∨ (∃ m, 0 < pendingMessages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n))) ∧ n ≥ 1) →
    (∀ et, electionHistory et → eterm et = t → ((n ≤ TSeq.len (logs v) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (logs v) k) ∨ (∃ e2, electionHistory e2 ∧ eterm et < eterm e2 ∧ eterm e2 ≤ currentTerm v ∧ ¬ (n ≤ TSeq.len (eentries e2) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (eentries e2) k)))))) := by
  grind

theorem split_HIKD :
  (∀ v, ∀ t n : Int, 0 ≤ t → 0 ≤ n → (((∃ l, pcRole l = Leader ∧ currentTerm l = t ∧ matchIndex l v ≥ n) ∨ (∃ m, 0 < messages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (0 < messages m ∨ 0 < pendingMessages m) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = t ∧ mcommitIndex m ≥ n))) ∧ n ≥ 1) →
    (t ≤ durTerm v) ∧ ((∀ et, electionHistory et → eterm et = t → ((n ≤ TSeq.len (durLogEntries v) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (durLogEntries v) k) ∨ (∃ e2, electionHistory e2 ∧ eterm et < eterm e2 ∧ eterm e2 ≤ durTerm v ∧ ¬ (n ≤ TSeq.len (eentries e2) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (eentries e2) k)))))) ↔
  ((∀ v, ∀ t n : Int, 0 ≤ t → 0 ≤ n → (((∃ l, pcRole l = Leader ∧ currentTerm l = t ∧ matchIndex l v ≥ n) ∨ (∃ m, 0 < messages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (0 < messages m ∨ 0 < pendingMessages m) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = t ∧ mcommitIndex m ≥ n))) ∧ n ≥ 1) →
    t ≤ durTerm v) ∧ (∀ v, ∀ t n : Int, 0 ≤ t → 0 ≤ n → (((∃ l, pcRole l = Leader ∧ currentTerm l = t ∧ matchIndex l v ≥ n) ∨ (∃ m, 0 < messages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (0 < messages m ∨ 0 < pendingMessages m) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = t ∧ mcommitIndex m ≥ n))) ∧ n ≥ 1) →
    (∀ et, electionHistory et → eterm et = t → ((n ≤ TSeq.len (durLogEntries v) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (durLogEntries v) k) ∨ (∃ e2, electionHistory e2 ∧ eterm et < eterm e2 ∧ eterm e2 ≤ durTerm v ∧ ¬ (n ≤ TSeq.len (eentries e2) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (eentries e2) k)))))) := by
  grind

theorem split_HIRQ :
  (∀ m, (0 < messages m ∨ 0 < pendingMessages m) → (mtype m = MsgKind.RequestVoteRequest ∧ pcRole (msource m) = Candidate ∧ currentTerm (msource m) = mterm m) → (mlastLogTerm m = lastTermOf (logs (msource m))) ∧ (mlastLogIndex m = TSeq.len (logs (msource m)))) ↔
  ((∀ m, (0 < messages m ∨ 0 < pendingMessages m) → (mtype m = MsgKind.RequestVoteRequest ∧ pcRole (msource m) = Candidate ∧ currentTerm (msource m) = mterm m) → mlastLogTerm m = lastTermOf (logs (msource m))) ∧ (∀ m, (0 < messages m ∨ 0 < pendingMessages m) → (mtype m = MsgKind.RequestVoteRequest ∧ pcRole (msource m) = Candidate ∧ currentTerm (msource m) = mterm m) → mlastLogIndex m = TSeq.len (logs (msource m)))) := by
  grind

theorem split_HIC4_log :
  (∀ i, (commitIndex i ≤ TSeq.len (logs i)) ∧ ((commitIndex i ≥ 1 → ∃ c, commitHistory c ∧ (TSeq.len (centries c) ≥ 1 ∧ (TSeq.nth (centries c) (TSeq.len (centries c))).term = cterm c) ∧ cterm c ≤ currentTerm i ∧ commitIndex i ≤ TSeq.len (centries c) ∧ ∀ k : Int, 1 ≤ k → k ≤ commitIndex i → TSeq.nth (logs i) k = TSeq.nth (centries c) k))) ↔
  ((∀ i, commitIndex i ≤ TSeq.len (logs i)) ∧ (∀ i, (commitIndex i ≥ 1 → ∃ c, commitHistory c ∧ (TSeq.len (centries c) ≥ 1 ∧ (TSeq.nth (centries c) (TSeq.len (centries c))).term = cterm c) ∧ cterm c ≤ currentTerm i ∧ commitIndex i ≤ TSeq.len (centries c) ∧ ∀ k : Int, 1 ≤ k → k ≤ commitIndex i → TSeq.nth (logs i) k = TSeq.nth (centries c) k))) := by
  grind

theorem split_HIC4_dur :
  (∀ i, (durCommitIndex i ≤ TSeq.len (durLogEntries i)) ∧ ((durCommitIndex i ≥ 1 → ∃ c, commitHistory c ∧ (TSeq.len (centries c) ≥ 1 ∧ (TSeq.nth (centries c) (TSeq.len (centries c))).term = cterm c) ∧ cterm c ≤ durTerm i ∧ durCommitIndex i ≤ TSeq.len (centries c) ∧ ∀ k : Int, 1 ≤ k → k ≤ durCommitIndex i → TSeq.nth (durLogEntries i) k = TSeq.nth (centries c) k))) ↔
  ((∀ i, durCommitIndex i ≤ TSeq.len (durLogEntries i)) ∧ (∀ i, (durCommitIndex i ≥ 1 → ∃ c, commitHistory c ∧ (TSeq.len (centries c) ≥ 1 ∧ (TSeq.nth (centries c) (TSeq.len (centries c))).term = cterm c) ∧ cterm c ≤ durTerm i ∧ durCommitIndex i ≤ TSeq.len (centries c) ∧ ∀ k : Int, 1 ≤ k → k ≤ durCommitIndex i → TSeq.nth (durLogEntries i) k = TSeq.nth (centries c) k))) := by
  grind

theorem split_HIHb :
  (∀ m, (0 < messages m ∨ 0 < pendingMessages m) → (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat) → (mprevLogIndex m = 0) ∧ (TSeq.len (mentries m) = 0)) ↔
  ((∀ m, (0 < messages m ∨ 0 < pendingMessages m) → (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat) → mprevLogIndex m = 0) ∧ (∀ m, (0 < messages m ∨ 0 < pendingMessages m) → (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat) → TSeq.len (mentries m) = 0)) := by
  grind

theorem split_HIDL :
  (∀ l, pcRole l = Leader → (durTerm l = currentTerm l) ∧ (isPrefixSeq (durLogEntries l) (logs l)) ∧ (commitIndex l ≤ TSeq.len (durLogEntries l)) ∧ ((∀ k, matchIndex l k ≤ TSeq.len (durLogEntries l))) ∧ ((∀ c, commitHistory c → cterm c = currentTerm l → TSeq.len (centries c) ≤ TSeq.len (durLogEntries l))) ∧ ((∀ e, electionHistory e → eterm e = currentTerm l → TSeq.len (eentries e) ≤ TSeq.len (durLogEntries l))) ∧ ((∀ m, (0 < messages m ∨ 0 < pendingMessages m) → (mtype m = MsgKind.AppendEntriesRequest ∧ mterm m = currentTerm l ∧ msource m = l) → mcommitIndex m ≤ commitIndex l)) ∧ ((∀ m, 0 < messages m → (mtype m = MsgKind.AppendEntriesRequest ∧ mterm m = currentTerm l ∧ msource m = l) → mprevLogIndex m + TSeq.len (mentries m) ≤ TSeq.len (durLogEntries l))) ∧ ((∀ m, 0 < messages m → (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ mterm m = currentTerm l ∧ mdest m = l) → mmatchIndex m ≤ TSeq.len (durLogEntries l))) ∧ ((∀ m, 0 < pendingMessages m → (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ mterm m = currentTerm l ∧ mdest m = l) → mmatchIndex m ≤ TSeq.len (durLogEntries l) ∨ (msource m = l ∧ mmatchIndex m ≤ TSeq.len (logs l))))) ↔
  ((∀ l, pcRole l = Leader → durTerm l = currentTerm l) ∧ (∀ l, pcRole l = Leader → isPrefixSeq (durLogEntries l) (logs l)) ∧ (∀ l, pcRole l = Leader → commitIndex l ≤ TSeq.len (durLogEntries l)) ∧ (∀ l, pcRole l = Leader → (∀ k, matchIndex l k ≤ TSeq.len (durLogEntries l))) ∧ (∀ l, pcRole l = Leader → (∀ c, commitHistory c → cterm c = currentTerm l → TSeq.len (centries c) ≤ TSeq.len (durLogEntries l))) ∧ (∀ l, pcRole l = Leader → (∀ e, electionHistory e → eterm e = currentTerm l → TSeq.len (eentries e) ≤ TSeq.len (durLogEntries l))) ∧ (∀ l, pcRole l = Leader → (∀ m, (0 < messages m ∨ 0 < pendingMessages m) → (mtype m = MsgKind.AppendEntriesRequest ∧ mterm m = currentTerm l ∧ msource m = l) → mcommitIndex m ≤ commitIndex l)) ∧ (∀ l, pcRole l = Leader → (∀ m, 0 < messages m → (mtype m = MsgKind.AppendEntriesRequest ∧ mterm m = currentTerm l ∧ msource m = l) → mprevLogIndex m + TSeq.len (mentries m) ≤ TSeq.len (durLogEntries l))) ∧ (∀ l, pcRole l = Leader → (∀ m, 0 < messages m → (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ mterm m = currentTerm l ∧ mdest m = l) → mmatchIndex m ≤ TSeq.len (durLogEntries l))) ∧ (∀ l, pcRole l = Leader → (∀ m, 0 < pendingMessages m → (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ mterm m = currentTerm l ∧ mdest m = l) → mmatchIndex m ≤ TSeq.len (durLogEntries l) ∨ (msource m = l ∧ mmatchIndex m ≤ TSeq.len (logs l))))) := by
  grind

/-! The model's own invariant `NumericDomains` (etcd_raft_revised.lean) follows from the given
clauses in one state, as the given-invariant gate requires a `derive` of it. Hypotheses: the
given clauses it needs, text copied verbatim; conclusion: its body, text copied verbatim. -/
theorem given_implies_NumericDomains
    (h_HTypeOK_messages_bag :
      ∀ m, 0 ≤ messages m)
    (h_HTypeOK_pendingMessages_bag :
      ∀ m, 0 ≤ pendingMessages m)
    (h_HTypeOK_currentTerm :
      ∀ i, 0 ≤ currentTerm i)
    (h_HTypeOK_log :
      ∀ i, (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs i) → ((TSeq.nth (logs i) k).kind = EntryKind.ValueEntry ∧ (TSeq.nth (logs i) k).val = 0 ∧ 0 ≤ (TSeq.nth (logs i) k).term)))
    (h_HTypeOK_commitIndex :
      ∀ i, 0 ≤ commitIndex i)
    (h_HTypeOK_matchIndex :
      ∀ i j, 0 ≤ matchIndex i j)
    (h_HTypeOK_durableState_currentTerm :
      ∀ i, 0 ≤ durTerm i)
    (h_HTypeOK_durableState_log :
      ∀ i, 0 ≤ durLogLen i)
    (h_HTypeOK_durableState_commitIndex :
      ∀ i, 0 ≤ durCommitIndex i)
    (h_ModelDomains_pendingConfChangeIndex :
      ∀ i, 0 ≤ pendingConfChangeIndex i)
    (h_ModelDomains_reconfigCount :
      0 ≤ reconfigCount) :
  (∀ i, 0 ≤ currentTerm i ∧ 0 ≤ commitIndex i ∧ 0 ≤ pendingConfChangeIndex i ∧
    0 ≤ durTerm i ∧ 0 ≤ durLogLen i ∧ 0 ≤ durCommitIndex i) ∧
  (∀ i j, 0 ≤ matchIndex i j) ∧ 0 ≤ reconfigCount ∧
  (∀ m, 0 ≤ messages m ∧ 0 ≤ pendingMessages m) ∧
  (∀ i (k : Int), 1 ≤ k → k ≤ TSeq.len (logs i) → 0 ≤ (TSeq.nth (logs i) k).term) := by
  grind

