import VeilRefinement.TLA
import VeilRefinement.TLA.FinSet
open TLA

/-! Each clause of `finite-clauses.lean` that differs from `given-invariants.lean` is equivalent
to it, in every state in which the model's assumptions on the two bags and the two window
clauses `GivenWindow_*` hold. `inNet m` and `inPending m` stand for
`TLA.BagMembership.contains m networkMessages` and `… networkPending`; the hypotheses `h_net`,
`h_pending`, `h_nonneg`, `h_pnonneg` are the model's assumptions `messages_contains` and
`messages_nonnegative` at the two bags (`messages` and `pendingMessages` are their
multiplicities). The model's symbols are otherwise
left abstract. -/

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
variable (inNet inPending : message → Prop)

theorem finite_HTypeOK_messages_bag
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ m, inNet m → 0 ≤ messages m) ↔
  (∀ m, 0 ≤ messages m) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HTypeOK_messages_domain
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ m, inNet m →
    (mtype m = MsgKind.RequestVoteRequest ∧ msubtype m = SubKind.NoSub ∧ 0 ≤ mterm m ∧ 0 ≤ mlastLogTerm m ∧ 0 ≤ mlastLogIndex m ∧ mvoteGranted m = false ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.RequestVoteResponse ∧ msubtype m = SubKind.NoSub ∧ 0 ≤ mterm m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.AppendEntriesRequest ∧ (msubtype m = SubKind.App ∨ msubtype m = SubKind.Heartbeat ∨ msubtype m = SubKind.Snapshot) ∧ 0 ≤ mterm m ∧ 0 ≤ mprevLogIndex m ∧ 0 ≤ mprevLogTerm m ∧ (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (mentries m) → ((TSeq.nth (mentries m) k).kind = EntryKind.ValueEntry ∧ (TSeq.nth (mentries m) k).val = 0 ∧ 0 ≤ (TSeq.nth (mentries m) k).term)) ∧ 0 ≤ mcommitIndex m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mvoteGranted m = false ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.AppendEntriesResponse ∧ (msubtype m = SubKind.App ∨ msubtype m = SubKind.Heartbeat ∨ msubtype m = SubKind.Snapshot) ∧ 0 ≤ mterm m ∧ 0 ≤ mmatchIndex m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mvoteGranted m = false ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer)) ↔
  (∀ m, 0 < messages m →
    (mtype m = MsgKind.RequestVoteRequest ∧ msubtype m = SubKind.NoSub ∧ 0 ≤ mterm m ∧ 0 ≤ mlastLogTerm m ∧ 0 ≤ mlastLogIndex m ∧ mvoteGranted m = false ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.RequestVoteResponse ∧ msubtype m = SubKind.NoSub ∧ 0 ≤ mterm m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.AppendEntriesRequest ∧ (msubtype m = SubKind.App ∨ msubtype m = SubKind.Heartbeat ∨ msubtype m = SubKind.Snapshot) ∧ 0 ≤ mterm m ∧ 0 ≤ mprevLogIndex m ∧ 0 ≤ mprevLogTerm m ∧ (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (mentries m) → ((TSeq.nth (mentries m) k).kind = EntryKind.ValueEntry ∧ (TSeq.nth (mentries m) k).val = 0 ∧ 0 ≤ (TSeq.nth (mentries m) k).term)) ∧ 0 ≤ mcommitIndex m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mvoteGranted m = false ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.AppendEntriesResponse ∧ (msubtype m = SubKind.App ∨ msubtype m = SubKind.Heartbeat ∨ msubtype m = SubKind.Snapshot) ∧ 0 ≤ mterm m ∧ 0 ≤ mmatchIndex m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mvoteGranted m = false ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer)) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HTypeOK_pendingMessages_bag
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ m, inPending m → 0 ≤ pendingMessages m) ↔
  (∀ m, 0 ≤ pendingMessages m) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HTypeOK_pendingMessages_domain
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ m, inPending m →
    (mtype m = MsgKind.RequestVoteRequest ∧ msubtype m = SubKind.NoSub ∧ 0 ≤ mterm m ∧ 0 ≤ mlastLogTerm m ∧ 0 ≤ mlastLogIndex m ∧ mvoteGranted m = false ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.RequestVoteResponse ∧ msubtype m = SubKind.NoSub ∧ 0 ≤ mterm m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.AppendEntriesRequest ∧ (msubtype m = SubKind.App ∨ msubtype m = SubKind.Heartbeat ∨ msubtype m = SubKind.Snapshot) ∧ 0 ≤ mterm m ∧ 0 ≤ mprevLogIndex m ∧ 0 ≤ mprevLogTerm m ∧ (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (mentries m) → ((TSeq.nth (mentries m) k).kind = EntryKind.ValueEntry ∧ (TSeq.nth (mentries m) k).val = 0 ∧ 0 ≤ (TSeq.nth (mentries m) k).term)) ∧ 0 ≤ mcommitIndex m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mvoteGranted m = false ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.AppendEntriesResponse ∧ (msubtype m = SubKind.App ∨ msubtype m = SubKind.Heartbeat ∨ msubtype m = SubKind.Snapshot) ∧ 0 ≤ mterm m ∧ 0 ≤ mmatchIndex m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mvoteGranted m = false ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer)) ↔
  (∀ m, 0 < pendingMessages m →
    (mtype m = MsgKind.RequestVoteRequest ∧ msubtype m = SubKind.NoSub ∧ 0 ≤ mterm m ∧ 0 ≤ mlastLogTerm m ∧ 0 ≤ mlastLogIndex m ∧ mvoteGranted m = false ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.RequestVoteResponse ∧ msubtype m = SubKind.NoSub ∧ 0 ≤ mterm m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.AppendEntriesRequest ∧ (msubtype m = SubKind.App ∨ msubtype m = SubKind.Heartbeat ∨ msubtype m = SubKind.Snapshot) ∧ 0 ≤ mterm m ∧ 0 ≤ mprevLogIndex m ∧ 0 ≤ mprevLogTerm m ∧ (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (mentries m) → ((TSeq.nth (mentries m) k).kind = EntryKind.ValueEntry ∧ (TSeq.nth (mentries m) k).val = 0 ∧ 0 ≤ (TSeq.nth (mentries m) k).term)) ∧ 0 ≤ mcommitIndex m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mvoteGranted m = false ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.AppendEntriesResponse ∧ (msubtype m = SubKind.App ∨ msubtype m = SubKind.Heartbeat ∨ msubtype m = SubKind.Snapshot) ∧ 0 ≤ mterm m ∧ 0 ≤ mmatchIndex m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mvoteGranted m = false ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer)) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIPend_durTerm
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ m, inPending m → durTerm (msource m) ≤ mterm m) ↔
  (∀ m, 0 < pendingMessages m → durTerm (msource m) ≤ mterm m) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIPend_term
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ m, inPending m → mterm m ≤ currentTerm (msource m)) ↔
  (∀ m, 0 < pendingMessages m → mterm m ≤ currentTerm (msource m)) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIPend_rv
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ m, inPending m → mtype m = MsgKind.RequestVoteRequest → msource m ≠ mdest m) ↔
  (∀ m, 0 < pendingMessages m → mtype m = MsgKind.RequestVoteRequest → msource m ≠ mdest m) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIPend_granted
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ m, inPending m → (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) → (currentTerm (msource m) > mterm m ∨ (currentTerm (msource m) = mterm m ∧ (votedForDef (msource m) ∧ votedFor (msource m) = mdest m)))) ↔
  (∀ m, 0 < pendingMessages m → (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) → (currentTerm (msource m) > mterm m ∨ (currentTerm (msource m) = mterm m ∧ (votedForDef (msource m) ∧ votedFor (msource m) = mdest m)))) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIPend_dest
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ m, inPending m → ((mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) ∧ msource m ≠ mdest m) → durTerm (mdest m) ≥ mterm m) ↔
  (∀ m, 0 < pendingMessages m → ((mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) ∧ msource m ≠ mdest m) → durTerm (mdest m) ≥ mterm m) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIMsg_term
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ m, inNet m → mterm m ≤ durTerm (msource m)) ↔
  (∀ m, 0 < messages m → mterm m ≤ durTerm (msource m)) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIMsg_rv
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ m, inNet m → mtype m = MsgKind.RequestVoteRequest → msource m ≠ mdest m) ↔
  (∀ m, 0 < messages m → mtype m = MsgKind.RequestVoteRequest → msource m ≠ mdest m) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIMsg_granted
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ m, inNet m → (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) → (durTerm (msource m) > mterm m ∨ (durTerm (msource m) = mterm m ∧ (durVotedForDef (msource m) ∧ durVotedFor (msource m) = mdest m)))) ↔
  (∀ m, 0 < messages m → (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) → (durTerm (msource m) > mterm m ∨ (durTerm (msource m) = mterm m ∧ (durVotedForDef (msource m) ∧ durVotedFor (msource m) = mdest m)))) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIMsg_dest
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ m, inNet m → (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) → durTerm (mdest m) ≥ mterm m) ↔
  (∀ m, 0 < messages m → (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) → durTerm (mdest m) ≥ mterm m) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIUnique
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ v c1 c2, ∀ t : Int, 0 ≤ t → t ≤ 10 → (((∃ m, (inNet m ∨ inPending m) ∧ (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) ∧ msource m = v ∧ mdest m = c1 ∧ mterm m = t) ∨ ((pcRole c1 = Candidate ∨ pcRole c1 = Leader) ∧ currentTerm c1 = t ∧ FinSet.mem v (votesGranted c1))) ∧
    ((∃ m, (inNet m ∨ inPending m) ∧ (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) ∧ msource m = v ∧ mdest m = c2 ∧ mterm m = t) ∨ ((pcRole c2 = Candidate ∨ pcRole c2 = Leader) ∧ currentTerm c2 = t ∧ FinSet.mem v (votesGranted c2)))) → c1 = c2) ↔
  (∀ v c1 c2, ∀ t : Int, 0 ≤ t → (((∃ m, (0 < messages m ∨ 0 < pendingMessages m) ∧ (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) ∧ msource m = v ∧ mdest m = c1 ∧ mterm m = t) ∨ ((pcRole c1 = Candidate ∨ pcRole c1 = Leader) ∧ currentTerm c1 = t ∧ FinSet.mem v (votesGranted c1))) ∧
    ((∃ m, (0 < messages m ∨ 0 < pendingMessages m) ∧ (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) ∧ msource m = v ∧ mdest m = c2 ∧ mterm m = t) ∨ ((pcRole c2 = Candidate ∨ pcRole c2 = Leader) ∧ currentTerm c2 = t ∧ FinSet.mem v (votesGranted c2)))) → c1 = c2) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIElec_rec_noOther
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ e, electionHistory e → (∀ c, c ≠ eserver e → ¬ (∃ Q : serverSet, (∀ s, FinSet.mem s Q → FinSet.mem s initServer) ∧ FinSet.card Q * 2 > FinSet.card initServer ∧ ∀ v, FinSet.mem v Q → (((∃ m, (inNet m ∨ inPending m) ∧ (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) ∧ msource m = v ∧ mdest m = c ∧ mterm m = eterm e) ∨ ((pcRole c = Candidate ∨ pcRole c = Leader) ∧ currentTerm c = eterm e ∧ FinSet.mem v (votesGranted c))) ∨ (currentTerm v < eterm e ∨ (currentTerm v = eterm e ∧ (¬ votedForDef v ∨ votedFor v = c)) ∨ durTerm v < eterm e ∨ (durTerm v = eterm e ∧ (¬ durVotedForDef v ∨ durVotedFor v = c))))))) ↔
  (∀ e, electionHistory e → (∀ c, c ≠ eserver e → ¬ (∃ Q : serverSet, (∀ s, FinSet.mem s Q → FinSet.mem s initServer) ∧ FinSet.card Q * 2 > FinSet.card initServer ∧ ∀ v, FinSet.mem v Q → (((∃ m, (0 < messages m ∨ 0 < pendingMessages m) ∧ (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) ∧ msource m = v ∧ mdest m = c ∧ mterm m = eterm e) ∨ ((pcRole c = Candidate ∨ pcRole c = Leader) ∧ currentTerm c = eterm e ∧ FinSet.mem v (votesGranted c))) ∨ (currentTerm v < eterm e ∨ (currentTerm v = eterm e ∧ (¬ votedForDef v ∨ votedFor v = c)) ∨ durTerm v < eterm e ∨ (durTerm v = eterm e ∧ (¬ durVotedForDef v ∨ durVotedFor v = c))))))) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIBMsg
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ m, (inNet m ∨ inPending m) → mtype m = MsgKind.AppendEntriesRequest →
    ∃ e, electionHistory e ∧ eterm e = mterm m ∧ eserver e = msource m ∧
    (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (mentries m) → TSeq.nth (mentries m) k = (if mprevLogIndex m + k ≤ TSeq.len (eentries e) then TSeq.nth (eentries e) (mprevLogIndex m + k) else ({ term := eterm e, kind := EntryKind.ValueEntry, val := 0 } : Entry))) ∧
    (mprevLogIndex m ≥ 1 → mprevLogTerm m = ((if mprevLogIndex m ≤ TSeq.len (eentries e) then TSeq.nth (eentries e) (mprevLogIndex m) else ({ term := eterm e, kind := EntryKind.ValueEntry, val := 0 } : Entry))).term)) ↔
  (∀ m, (0 < messages m ∨ 0 < pendingMessages m) → mtype m = MsgKind.AppendEntriesRequest →
    ∃ e, electionHistory e ∧ eterm e = mterm m ∧ eserver e = msource m ∧
    (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (mentries m) → TSeq.nth (mentries m) k = (if mprevLogIndex m + k ≤ TSeq.len (eentries e) then TSeq.nth (eentries e) (mprevLogIndex m + k) else ({ term := eterm e, kind := EntryKind.ValueEntry, val := 0 } : Entry))) ∧
    (mprevLogIndex m ≥ 1 → mprevLogTerm m = ((if mprevLogIndex m ≤ TSeq.len (eentries e) then TSeq.nth (eentries e) (mprevLogIndex m) else ({ term := eterm e, kind := EntryKind.ValueEntry, val := 0 } : Entry))).term)) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIBMax_msg
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ s, pcRole s = Leader → (∀ m, (inNet m ∨ inPending m) → (mtype m = MsgKind.AppendEntriesRequest ∧ mterm m = currentTerm s) → mprevLogIndex m + TSeq.len (mentries m) ≤ TSeq.len (logs s))) ↔
  (∀ s, pcRole s = Leader → (∀ m, (0 < messages m ∨ 0 < pendingMessages m) → (mtype m = MsgKind.AppendEntriesRequest ∧ mterm m = currentTerm s) → mprevLogIndex m + TSeq.len (mentries m) ≤ TSeq.len (logs s))) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIK_term
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ v, ∀ t : Int, 0 ≤ t → t ≤ 10 → ∀ n : Int, 0 ≤ n → n ≤ 10 → ((((∃ l, pcRole l = Leader ∧ currentTerm l = t ∧ matchIndex l v ≥ n) ∨ (∃ m, inNet m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (inNet m ∨ inPending m) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = t ∧ mcommitIndex m ≥ n))) ∨ (∃ m, inPending m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n))) ∧ n ≥ 1) →
    t ≤ currentTerm v) ↔
  (∀ v, ∀ t n : Int, 0 ≤ t → 0 ≤ n → ((((∃ l, pcRole l = Leader ∧ currentTerm l = t ∧ matchIndex l v ≥ n) ∨ (∃ m, 0 < messages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (0 < messages m ∨ 0 < pendingMessages m) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = t ∧ mcommitIndex m ≥ n))) ∨ (∃ m, 0 < pendingMessages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n))) ∧ n ≥ 1) →
    t ≤ currentTerm v) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIK_elec
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ v, ∀ t : Int, 0 ≤ t → t ≤ 10 → ∀ n : Int, 0 ≤ n → n ≤ 10 → ((((∃ l, pcRole l = Leader ∧ currentTerm l = t ∧ matchIndex l v ≥ n) ∨ (∃ m, inNet m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (inNet m ∨ inPending m) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = t ∧ mcommitIndex m ≥ n))) ∨ (∃ m, inPending m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n))) ∧ n ≥ 1) →
    (∃ e, electionHistory e ∧ eterm e = t)) ↔
  (∀ v, ∀ t n : Int, 0 ≤ t → 0 ≤ n → ((((∃ l, pcRole l = Leader ∧ currentTerm l = t ∧ matchIndex l v ≥ n) ∨ (∃ m, 0 < messages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (0 < messages m ∨ 0 < pendingMessages m) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = t ∧ mcommitIndex m ≥ n))) ∨ (∃ m, 0 < pendingMessages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n))) ∧ n ≥ 1) →
    (∃ e, electionHistory e ∧ eterm e = t)) := by
  simp only [h_net, h_pending] at *
  constructor
  · intro h v t n ht hn hp
    have hb : t ≤ 10 ∧ n ≤ 10 := by grind
    exact h v t ht hb.1 n hn hb.2 hp
  · intro h v t ht _ n hn _ hp
    exact h v t n ht hn hp

theorem finite_HIK_log
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ v, ∀ t : Int, 0 ≤ t → t ≤ 10 → ∀ n : Int, 0 ≤ n → n ≤ 10 → ((((∃ l, pcRole l = Leader ∧ currentTerm l = t ∧ matchIndex l v ≥ n) ∨ (∃ m, inNet m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (inNet m ∨ inPending m) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = t ∧ mcommitIndex m ≥ n))) ∨ (∃ m, inPending m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n))) ∧ n ≥ 1) →
    (∀ et, electionHistory et → eterm et = t → ((n ≤ TSeq.len (logs v) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (logs v) k) ∨ (∃ e2, electionHistory e2 ∧ eterm et < eterm e2 ∧ eterm e2 ≤ currentTerm v ∧ ¬ (n ≤ TSeq.len (eentries e2) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (eentries e2) k))))) ↔
  (∀ v, ∀ t n : Int, 0 ≤ t → 0 ≤ n → ((((∃ l, pcRole l = Leader ∧ currentTerm l = t ∧ matchIndex l v ≥ n) ∨ (∃ m, 0 < messages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (0 < messages m ∨ 0 < pendingMessages m) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = t ∧ mcommitIndex m ≥ n))) ∨ (∃ m, 0 < pendingMessages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n))) ∧ n ≥ 1) →
    (∀ et, electionHistory et → eterm et = t → ((n ≤ TSeq.len (logs v) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (logs v) k) ∨ (∃ e2, electionHistory e2 ∧ eterm et < eterm e2 ∧ eterm e2 ≤ currentTerm v ∧ ¬ (n ≤ TSeq.len (eentries e2) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (eentries e2) k))))) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIKD_term
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ v, ∀ t : Int, 0 ≤ t → t ≤ 10 → ∀ n : Int, 0 ≤ n → n ≤ 10 → (((∃ l, pcRole l = Leader ∧ currentTerm l = t ∧ matchIndex l v ≥ n) ∨ (∃ m, inNet m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (inNet m ∨ inPending m) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = t ∧ mcommitIndex m ≥ n))) ∧ n ≥ 1) →
    t ≤ durTerm v) ↔
  (∀ v, ∀ t n : Int, 0 ≤ t → 0 ≤ n → (((∃ l, pcRole l = Leader ∧ currentTerm l = t ∧ matchIndex l v ≥ n) ∨ (∃ m, 0 < messages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (0 < messages m ∨ 0 < pendingMessages m) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = t ∧ mcommitIndex m ≥ n))) ∧ n ≥ 1) →
    t ≤ durTerm v) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIKD_log
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ v, ∀ t : Int, 0 ≤ t → t ≤ 10 → ∀ n : Int, 0 ≤ n → n ≤ 10 → (((∃ l, pcRole l = Leader ∧ currentTerm l = t ∧ matchIndex l v ≥ n) ∨ (∃ m, inNet m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (inNet m ∨ inPending m) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = t ∧ mcommitIndex m ≥ n))) ∧ n ≥ 1) →
    (∀ et, electionHistory et → eterm et = t → ((n ≤ TSeq.len (durLogEntries v) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (durLogEntries v) k) ∨ (∃ e2, electionHistory e2 ∧ eterm et < eterm e2 ∧ eterm e2 ≤ durTerm v ∧ ¬ (n ≤ TSeq.len (eentries e2) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (eentries e2) k))))) ↔
  (∀ v, ∀ t n : Int, 0 ≤ t → 0 ≤ n → (((∃ l, pcRole l = Leader ∧ currentTerm l = t ∧ matchIndex l v ≥ n) ∨ (∃ m, 0 < messages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (0 < messages m ∨ 0 < pendingMessages m) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = t ∧ mcommitIndex m ≥ n))) ∧ n ≥ 1) →
    (∀ et, electionHistory et → eterm et = t → ((n ≤ TSeq.len (durLogEntries v) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (durLogEntries v) k) ∨ (∃ e2, electionHistory e2 ∧ eterm et < eterm e2 ∧ eterm e2 ≤ durTerm v ∧ ¬ (n ≤ TSeq.len (eentries e2) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (eentries e2) k))))) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIEL
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ e, electionHistory e → (∃ Q : serverSet, (∀ s, FinSet.mem s Q → FinSet.mem s initServer) ∧ FinSet.card Q * 2 > FinSet.card initServer ∧ ∀ v, FinSet.mem v Q → durTerm v ≥ eterm e ∧
    (∀ et, electionHistory et → ∀ n : Int, 0 ≤ n → n ≤ 10 →
      (eterm et < eterm e ∧ n > TSeq.len (eentries et) ∧ (((∃ l, pcRole l = Leader ∧ currentTerm l = eterm et ∧ matchIndex l v ≥ n) ∨ (∃ m, inNet m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = eterm et ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (inNet m ∨ inPending m) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = eterm et ∧ mcommitIndex m ≥ n))) ∨ (∃ m, inPending m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = eterm et ∧ mmatchIndex m ≥ n)))) →
      ((n ≤ TSeq.len (eentries e) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (eentries e) k) ∨ (∃ e2, electionHistory e2 ∧ eterm et < eterm e2 ∧ eterm e2 ≤ eterm e - 1 ∧ ¬ (n ≤ TSeq.len (eentries e2) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (eentries e2) k)))))) ↔
  (∀ e, electionHistory e → (∃ Q : serverSet, (∀ s, FinSet.mem s Q → FinSet.mem s initServer) ∧ FinSet.card Q * 2 > FinSet.card initServer ∧ ∀ v, FinSet.mem v Q → durTerm v ≥ eterm e ∧
    (∀ et, electionHistory et → ∀ n : Int, 0 ≤ n →
      (eterm et < eterm e ∧ n > TSeq.len (eentries et) ∧ (((∃ l, pcRole l = Leader ∧ currentTerm l = eterm et ∧ matchIndex l v ≥ n) ∨ (∃ m, 0 < messages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = eterm et ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (0 < messages m ∨ 0 < pendingMessages m) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = eterm et ∧ mcommitIndex m ≥ n))) ∨ (∃ m, 0 < pendingMessages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = eterm et ∧ mmatchIndex m ≥ n)))) →
      ((n ≤ TSeq.len (eentries e) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (eentries e) k) ∨ (∃ e2, electionHistory e2 ∧ eterm et < eterm e2 ∧ eterm e2 ≤ eterm e - 1 ∧ ¬ (n ≤ TSeq.len (eentries e2) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (eentries e2) k)))))) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIVG
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ c v, (pcRole c = Candidate ∧ (FinSet.mem v (votesGranted c) ∨ (∃ m, (inNet m ∨ inPending m) ∧ (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) ∧ msource m = v ∧ mdest m = c ∧ mterm m = currentTerm c))) →
    ∀ et, electionHistory et → ∀ n : Int, 0 ≤ n → n ≤ 10 →
      (eterm et < currentTerm c ∧ n > TSeq.len (eentries et) ∧ (((∃ l, pcRole l = Leader ∧ currentTerm l = eterm et ∧ matchIndex l v ≥ n) ∨ (∃ m, inNet m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = eterm et ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (inNet m ∨ inPending m) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = eterm et ∧ mcommitIndex m ≥ n))) ∨ (∃ m, inPending m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = eterm et ∧ mmatchIndex m ≥ n)))) →
      ((n ≤ TSeq.len (logs c) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (logs c) k) ∨ (∃ e2, electionHistory e2 ∧ eterm et < eterm e2 ∧ eterm e2 ≤ currentTerm c ∧ ¬ (n ≤ TSeq.len (eentries e2) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (eentries e2) k)))) ↔
  (∀ c v, (pcRole c = Candidate ∧ (FinSet.mem v (votesGranted c) ∨ (∃ m, (0 < messages m ∨ 0 < pendingMessages m) ∧ (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) ∧ msource m = v ∧ mdest m = c ∧ mterm m = currentTerm c))) →
    ∀ et, electionHistory et → ∀ n : Int, 0 ≤ n →
      (eterm et < currentTerm c ∧ n > TSeq.len (eentries et) ∧ (((∃ l, pcRole l = Leader ∧ currentTerm l = eterm et ∧ matchIndex l v ≥ n) ∨ (∃ m, 0 < messages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = eterm et ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (0 < messages m ∨ 0 < pendingMessages m) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = eterm et ∧ mcommitIndex m ≥ n))) ∨ (∃ m, 0 < pendingMessages m ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = eterm et ∧ mmatchIndex m ≥ n)))) →
      ((n ≤ TSeq.len (logs c) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (logs c) k) ∨ (∃ e2, electionHistory e2 ∧ eterm et < eterm e2 ∧ eterm e2 ≤ currentTerm c ∧ ¬ (n ≤ TSeq.len (eentries e2) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (eentries e2) k)))) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIRQ_lastTerm
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ m, (inNet m ∨ inPending m) → (mtype m = MsgKind.RequestVoteRequest ∧ pcRole (msource m) = Candidate ∧ currentTerm (msource m) = mterm m) → mlastLogTerm m = lastTermOf (logs (msource m))) ↔
  (∀ m, (0 < messages m ∨ 0 < pendingMessages m) → (mtype m = MsgKind.RequestVoteRequest ∧ pcRole (msource m) = Candidate ∧ currentTerm (msource m) = mterm m) → mlastLogTerm m = lastTermOf (logs (msource m))) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIRQ_lastIndex
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ m, (inNet m ∨ inPending m) → (mtype m = MsgKind.RequestVoteRequest ∧ pcRole (msource m) = Candidate ∧ currentTerm (msource m) = mterm m) → mlastLogIndex m = TSeq.len (logs (msource m))) ↔
  (∀ m, (0 < messages m ∨ 0 < pendingMessages m) → (mtype m = MsgKind.RequestVoteRequest ∧ pcRole (msource m) = Candidate ∧ currentTerm (msource m) = mterm m) → mlastLogIndex m = TSeq.len (logs (msource m))) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIAEC
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ m, (inNet m ∨ inPending m) → (mtype m = MsgKind.AppendEntriesRequest ∧ mcommitIndex m ≥ 1) →
    ∃ c, commitHistory c ∧ (TSeq.len (centries c) ≥ 1 ∧ (TSeq.nth (centries c) (TSeq.len (centries c))).term = cterm c) ∧ cterm c ≤ mterm m ∧ mcommitIndex m ≤ TSeq.len (centries c)) ↔
  (∀ m, (0 < messages m ∨ 0 < pendingMessages m) → (mtype m = MsgKind.AppendEntriesRequest ∧ mcommitIndex m ≥ 1) →
    ∃ c, commitHistory c ∧ (TSeq.len (centries c) ≥ 1 ∧ (TSeq.nth (centries c) (TSeq.len (centries c))).term = cterm c) ∧ cterm c ≤ mterm m ∧ mcommitIndex m ≤ TSeq.len (centries c)) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIHb_prev
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ m, (inNet m ∨ inPending m) → (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat) → mprevLogIndex m = 0) ↔
  (∀ m, (0 < messages m ∨ 0 < pendingMessages m) → (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat) → mprevLogIndex m = 0) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIHb_entries
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ m, (inNet m ∨ inPending m) → (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat) → TSeq.len (mentries m) = 0) ↔
  (∀ m, (0 < messages m ∨ 0 < pendingMessages m) → (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat) → TSeq.len (mentries m) = 0) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIQC
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ c, commitHistory c → (TSeq.len (centries c) ≥ 1 ∧ (TSeq.nth (centries c) (TSeq.len (centries c))).term = cterm c) → (∃ Q : serverSet, (∀ s, FinSet.mem s Q → FinSet.mem s initServer) ∧ FinSet.card Q * 2 > FinSet.card initServer ∧ ∀ k, FinSet.mem k Q →
    durTerm k ≥ cterm c ∧ isPrefixSeq (centries c) (logs k) ∧ isPrefixSeq (centries c) (durLogEntries k) ∧
    ∀ c2, ((pcRole c2 = Candidate ∧ (FinSet.mem k (votesGranted c2) ∨ (∃ m, (inNet m ∨ inPending m) ∧ (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) ∧ msource m = k ∧ mdest m = c2 ∧ mterm m = currentTerm c2))) ∧ currentTerm c2 > cterm c) → isPrefixSeq (centries c) (logs c2))) ↔
  (∀ c, commitHistory c → (TSeq.len (centries c) ≥ 1 ∧ (TSeq.nth (centries c) (TSeq.len (centries c))).term = cterm c) → (∃ Q : serverSet, (∀ s, FinSet.mem s Q → FinSet.mem s initServer) ∧ FinSet.card Q * 2 > FinSet.card initServer ∧ ∀ k, FinSet.mem k Q →
    durTerm k ≥ cterm c ∧ isPrefixSeq (centries c) (logs k) ∧ isPrefixSeq (centries c) (durLogEntries k) ∧
    ∀ c2, ((pcRole c2 = Candidate ∧ (FinSet.mem k (votesGranted c2) ∨ (∃ m, (0 < messages m ∨ 0 < pendingMessages m) ∧ (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) ∧ msource m = k ∧ mdest m = c2 ∧ mterm m = currentTerm c2))) ∧ currentTerm c2 > cterm c) → isPrefixSeq (centries c) (logs c2))) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIAck
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ m, (inNet m ∨ inPending m) → (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true) →
    ∃ e, electionHistory e ∧ eterm e = mterm m ∧ eserver e = mdest m) ↔
  (∀ m, (0 < messages m ∨ 0 < pendingMessages m) → (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true) →
    ∃ e, electionHistory e ∧ eterm e = mterm m ∧ eserver e = mdest m) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIDL_aeCommit
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ l, pcRole l = Leader → (∀ m, (inNet m ∨ inPending m) → (mtype m = MsgKind.AppendEntriesRequest ∧ mterm m = currentTerm l ∧ msource m = l) → mcommitIndex m ≤ commitIndex l)) ↔
  (∀ l, pcRole l = Leader → (∀ m, (0 < messages m ∨ 0 < pendingMessages m) → (mtype m = MsgKind.AppendEntriesRequest ∧ mterm m = currentTerm l ∧ msource m = l) → mcommitIndex m ≤ commitIndex l)) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIDL_aeSent
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ l, pcRole l = Leader → (∀ m, inNet m → (mtype m = MsgKind.AppendEntriesRequest ∧ mterm m = currentTerm l ∧ msource m = l) → mprevLogIndex m + TSeq.len (mentries m) ≤ TSeq.len (durLogEntries l))) ↔
  (∀ l, pcRole l = Leader → (∀ m, 0 < messages m → (mtype m = MsgKind.AppendEntriesRequest ∧ mterm m = currentTerm l ∧ msource m = l) → mprevLogIndex m + TSeq.len (mentries m) ≤ TSeq.len (durLogEntries l))) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIDL_ackSent
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ l, pcRole l = Leader → (∀ m, inNet m → (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ mterm m = currentTerm l ∧ mdest m = l) → mmatchIndex m ≤ TSeq.len (durLogEntries l))) ↔
  (∀ l, pcRole l = Leader → (∀ m, 0 < messages m → (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ mterm m = currentTerm l ∧ mdest m = l) → mmatchIndex m ≤ TSeq.len (durLogEntries l))) := by
  simp only [h_net, h_pending] at *
  all_goals grind

theorem finite_HIDL_ackPending
    (h_net : ∀ m, inNet m ↔ 0 < messages m)
    (h_pending : ∀ m, inPending m ↔ 0 < pendingMessages m)
    (h_nonneg : ∀ m, 0 ≤ messages m)
    (h_pnonneg : ∀ m, 0 ≤ pendingMessages m)
    (h_GivenWindow_servers : ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10)
    (h_GivenWindow_messages : ∀ m, (inNet m ∨ inPending m) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10) :
  (∀ l, pcRole l = Leader → (∀ m, inPending m → (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ mterm m = currentTerm l ∧ mdest m = l) → mmatchIndex m ≤ TSeq.len (durLogEntries l) ∨ (msource m = l ∧ mmatchIndex m ≤ TSeq.len (logs l)))) ↔
  (∀ l, pcRole l = Leader → (∀ m, 0 < pendingMessages m → (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ mterm m = currentTerm l ∧ mdest m = l) → mmatchIndex m ≤ TSeq.len (durLogEntries l) ∨ (msource m = l ∧ mmatchIndex m ≤ TSeq.len (logs l)))) := by
  simp only [h_net, h_pending] at *
  all_goals grind

