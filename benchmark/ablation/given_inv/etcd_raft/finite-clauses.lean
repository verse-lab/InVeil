-- The window the bounded Nat quantifiers below rely on (`finite-equivalence.lean`).
invariant [GivenWindow_servers]
  ∀ i, currentTerm i ≤ 10 ∧ ∀ j, matchIndex i j ≤ 10

invariant [GivenWindow_messages]
  ∀ m, (TLA.BagMembership.contains m networkMessages ∨ TLA.BagMembership.contains m networkPending) → mterm m ≤ 10 ∧ mmatchIndex m ≤ 10 ∧ mcommitIndex m ≤ 10

invariant [HTypeOK_messages_bag]
  ∀ m, TLA.BagMembership.contains m networkMessages → 0 ≤ messages m

invariant [HTypeOK_messages_domain]
  ∀ m, TLA.BagMembership.contains m networkMessages →
    (mtype m = MsgKind.RequestVoteRequest ∧ msubtype m = SubKind.NoSub ∧ 0 ≤ mterm m ∧ 0 ≤ mlastLogTerm m ∧ 0 ≤ mlastLogIndex m ∧ mvoteGranted m = false ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.RequestVoteResponse ∧ msubtype m = SubKind.NoSub ∧ 0 ≤ mterm m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.AppendEntriesRequest ∧ (msubtype m = SubKind.App ∨ msubtype m = SubKind.Heartbeat ∨ msubtype m = SubKind.Snapshot) ∧ 0 ≤ mterm m ∧ 0 ≤ mprevLogIndex m ∧ 0 ≤ mprevLogTerm m ∧ (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (mentries m) → ((TSeq.nth (mentries m) k).kind = EntryKind.ValueEntry ∧ (TSeq.nth (mentries m) k).val = 0 ∧ 0 ≤ (TSeq.nth (mentries m) k).term)) ∧ 0 ≤ mcommitIndex m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mvoteGranted m = false ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.AppendEntriesResponse ∧ (msubtype m = SubKind.App ∨ msubtype m = SubKind.Heartbeat ∨ msubtype m = SubKind.Snapshot) ∧ 0 ≤ mterm m ∧ 0 ≤ mmatchIndex m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mvoteGranted m = false ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer)

invariant [HTypeOK_pendingMessages_bag]
  ∀ m, TLA.BagMembership.contains m networkPending → 0 ≤ pendingMessages m

invariant [HTypeOK_pendingMessages_domain]
  ∀ m, TLA.BagMembership.contains m networkPending →
    (mtype m = MsgKind.RequestVoteRequest ∧ msubtype m = SubKind.NoSub ∧ 0 ≤ mterm m ∧ 0 ≤ mlastLogTerm m ∧ 0 ≤ mlastLogIndex m ∧ mvoteGranted m = false ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.RequestVoteResponse ∧ msubtype m = SubKind.NoSub ∧ 0 ≤ mterm m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.AppendEntriesRequest ∧ (msubtype m = SubKind.App ∨ msubtype m = SubKind.Heartbeat ∨ msubtype m = SubKind.Snapshot) ∧ 0 ≤ mterm m ∧ 0 ≤ mprevLogIndex m ∧ 0 ≤ mprevLogTerm m ∧ (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (mentries m) → ((TSeq.nth (mentries m) k).kind = EntryKind.ValueEntry ∧ (TSeq.nth (mentries m) k).val = 0 ∧ 0 ≤ (TSeq.nth (mentries m) k).term)) ∧ 0 ≤ mcommitIndex m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mvoteGranted m = false ∧ msuccess m = false ∧ mmatchIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer) ∨
    (mtype m = MsgKind.AppendEntriesResponse ∧ (msubtype m = SubKind.App ∨ msubtype m = SubKind.Heartbeat ∨ msubtype m = SubKind.Snapshot) ∧ 0 ≤ mterm m ∧ 0 ≤ mmatchIndex m ∧ mlastLogTerm m = 0 ∧ mlastLogIndex m = 0 ∧ mvoteGranted m = false ∧ mprevLogIndex m = 0 ∧ mprevLogTerm m = 0 ∧ mentries m = TSeq.empty ∧ mcommitIndex m = 0 ∧ FinSet.mem (msource m) initServer ∧ FinSet.mem (mdest m) initServer)

invariant [HTypeOK_currentTerm]
  ∀ i, 0 ≤ currentTerm i

invariant [HTypeOK_votedFor]
  ∀ i, ¬ votedForDef i → votedFor i = nilServer

invariant [HTypeOK_log]
  ∀ i, (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs i) → ((TSeq.nth (logs i) k).kind = EntryKind.ValueEntry ∧ (TSeq.nth (logs i) k).val = 0 ∧ 0 ≤ (TSeq.nth (logs i) k).term))

invariant [HTypeOK_commitIndex]
  ∀ i, 0 ≤ commitIndex i

invariant [HTypeOK_votesGranted]
  ∀ i s, FinSet.mem s (votesGranted i) → FinSet.mem s initServer

invariant [HTypeOK_matchIndex]
  ∀ i j, 0 ≤ matchIndex i j

invariant [HTypeOK_config_joint1]
  ∀ i, configJoint1 i = initServer

invariant [HTypeOK_config_joint2]
  ∀ i, configJoint2 i = FinSet.empty

invariant [HTypeOK_config_learners]
  ∀ i, configLearners i = FinSet.empty

invariant [HTypeOK_durableState_currentTerm]
  ∀ i, 0 ≤ durTerm i

invariant [HTypeOK_durableState_votedFor]
  ∀ i, (¬ durVotedForDef i → durVotedFor i = nilServer)

invariant [HTypeOK_durableState_log]
  ∀ i, 0 ≤ durLogLen i

invariant [HTypeOK_durableState_logEntries]
  ∀ i, (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (durLogEntries i) → ((TSeq.nth (durLogEntries i) k).kind = EntryKind.ValueEntry ∧ (TSeq.nth (durLogEntries i) k).val = 0 ∧ 0 ≤ (TSeq.nth (durLogEntries i) k).term))

invariant [HTypeOK_durableState_commitIndex]
  ∀ i, 0 ≤ durCommitIndex i

invariant [HTypeOK_durableState_joint1]
  ∀ i, durJoint1 i = initServer

invariant [HTypeOK_durableState_joint2]
  ∀ i, durJoint2 i = FinSet.empty

invariant [HTypeOK_durableState_learners]
  ∀ i, durLearners i = FinSet.empty

invariant [HTypeOK_electionHistory_term]
  ∀ e, electionHistory e → 0 ≤ eterm e

invariant [HTypeOK_electionHistory_entries]
  ∀ e, electionHistory e → (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (eentries e) → ((TSeq.nth (eentries e) k).kind = EntryKind.ValueEntry ∧ (TSeq.nth (eentries e) k).val = 0 ∧ 0 ≤ (TSeq.nth (eentries e) k).term))

invariant [HIDur_log]
  ∀ i, durLogLen i = TSeq.len (durLogEntries i)

invariant [HIDur_term]
  ∀ i, durTerm i ≤ currentTerm i

invariant [HIDur_commit]
  ∀ i, durCommitIndex i ≤ commitIndex i

invariant [HIDur_vote_def]
  ∀ i, (durTerm i = currentTerm i ∧ durVotedForDef i) → votedForDef i

invariant [HIDur_vote_eq]
  ∀ i, (durTerm i = currentTerm i ∧ durVotedForDef i) → votedFor i = durVotedFor i

invariant [HIRole_self_init]
  ∀ i, (pcRole i = Candidate ∨ pcRole i = Leader) → FinSet.mem i initServer

invariant [HIRole_self_def]
  ∀ i, (pcRole i = Candidate ∨ pcRole i = Leader) → votedForDef i

invariant [HIRole_self_eq]
  ∀ i, (pcRole i = Candidate ∨ pcRole i = Leader) → votedFor i = i

invariant [HIRole_cand_log]
  ∀ i, (pcRole i = Candidate ∧ durTerm i = currentTerm i) → durLogEntries i = logs i

invariant [HIRole_cand_def]
  ∀ i, (pcRole i = Candidate ∧ durTerm i = currentTerm i) → durVotedForDef i

invariant [HIRole_cand_eq]
  ∀ i, (pcRole i = Candidate ∧ durTerm i = currentTerm i) → durVotedFor i = i

invariant [HIRole_granted]
  ∀ i, ((pcRole i = Candidate ∨ pcRole i = Leader) ∧ votesGranted i ≠ FinSet.empty) → durTerm i = currentTerm i

invariant [HIRole_leader]
  ∀ i, pcRole i = Leader → (∃ Q : serverSet, (∀ s, FinSet.mem s Q → FinSet.mem s initServer) ∧ FinSet.card Q * 2 > FinSet.card initServer ∧ ∀ s, FinSet.mem s Q → FinSet.mem s (votesGranted i))

invariant [HIRole_votes]
  ∀ i, (pcRole i = Candidate ∨ pcRole i = Leader) → ∀ v, FinSet.mem v (votesGranted i) → (durTerm v > currentTerm i ∨ (durTerm v = currentTerm i ∧ (durVotedForDef v ∧ durVotedFor v = i)))

invariant [HIPend_durTerm]
  ∀ m, TLA.BagMembership.contains m networkPending → durTerm (msource m) ≤ mterm m

invariant [HIPend_term]
  ∀ m, TLA.BagMembership.contains m networkPending → mterm m ≤ currentTerm (msource m)

invariant [HIPend_rv]
  ∀ m, TLA.BagMembership.contains m networkPending → mtype m = MsgKind.RequestVoteRequest → msource m ≠ mdest m

invariant [HIPend_granted]
  ∀ m, TLA.BagMembership.contains m networkPending → (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) → (currentTerm (msource m) > mterm m ∨ (currentTerm (msource m) = mterm m ∧ (votedForDef (msource m) ∧ votedFor (msource m) = mdest m)))

invariant [HIPend_dest]
  ∀ m, TLA.BagMembership.contains m networkPending → ((mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) ∧ msource m ≠ mdest m) → durTerm (mdest m) ≥ mterm m

invariant [HIMsg_term]
  ∀ m, TLA.BagMembership.contains m networkMessages → mterm m ≤ durTerm (msource m)

invariant [HIMsg_rv]
  ∀ m, TLA.BagMembership.contains m networkMessages → mtype m = MsgKind.RequestVoteRequest → msource m ≠ mdest m

invariant [HIMsg_granted]
  ∀ m, TLA.BagMembership.contains m networkMessages → (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) → (durTerm (msource m) > mterm m ∨ (durTerm (msource m) = mterm m ∧ (durVotedForDef (msource m) ∧ durVotedFor (msource m) = mdest m)))

invariant [HIMsg_dest]
  ∀ m, TLA.BagMembership.contains m networkMessages → (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) → durTerm (mdest m) ≥ mterm m

invariant [HIUnique]
  ∀ v c1 c2, ∀ t : Int, 0 ≤ t → t ≤ 10 → (((∃ m, (TLA.BagMembership.contains m networkMessages ∨ TLA.BagMembership.contains m networkPending) ∧ (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) ∧ msource m = v ∧ mdest m = c1 ∧ mterm m = t) ∨ ((pcRole c1 = Candidate ∨ pcRole c1 = Leader) ∧ currentTerm c1 = t ∧ FinSet.mem v (votesGranted c1))) ∧
    ((∃ m, (TLA.BagMembership.contains m networkMessages ∨ TLA.BagMembership.contains m networkPending) ∧ (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) ∧ msource m = v ∧ mdest m = c2 ∧ mterm m = t) ∨ ((pcRole c2 = Candidate ∨ pcRole c2 = Leader) ∧ currentTerm c2 = t ∧ FinSet.mem v (votesGranted c2)))) → c1 = c2

invariant [HIElec_rec_durTerm]
  ∀ e, electionHistory e → durTerm (eserver e) ≥ eterm e

invariant [HIElec_rec_cand]
  ∀ e, electionHistory e → (pcRole (eserver e) = Candidate → currentTerm (eserver e) > eterm e)

invariant [HIElec_rec_quorum]
  ∀ e, electionHistory e → (∃ Q : serverSet, (∀ s, FinSet.mem s Q → FinSet.mem s initServer) ∧ FinSet.card Q * 2 > FinSet.card initServer ∧ ∀ v, FinSet.mem v Q → durTerm v ≥ eterm e)

invariant [HIElec_rec_noOther]
  ∀ e, electionHistory e → (∀ c, c ≠ eserver e → ¬ (∃ Q : serverSet, (∀ s, FinSet.mem s Q → FinSet.mem s initServer) ∧ FinSet.card Q * 2 > FinSet.card initServer ∧ ∀ v, FinSet.mem v Q → (((∃ m, (TLA.BagMembership.contains m networkMessages ∨ TLA.BagMembership.contains m networkPending) ∧ (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) ∧ msource m = v ∧ mdest m = c ∧ mterm m = eterm e) ∨ ((pcRole c = Candidate ∨ pcRole c = Leader) ∧ currentTerm c = eterm e ∧ FinSet.mem v (votesGranted c))) ∨ (currentTerm v < eterm e ∨ (currentTerm v = eterm e ∧ (¬ votedForDef v ∨ votedFor v = c)) ∨ durTerm v < eterm e ∨ (durTerm v = eterm e ∧ (¬ durVotedForDef v ∨ durVotedFor v = c))))))

invariant [HIElec_unique]
  ∀ e1, electionHistory e1 → ∀ e2, electionHistory e2 → eterm e1 = eterm e2 → e1 = e2

invariant [HIElec_leader]
  ∀ i, pcRole i = Leader → ∃ e, electionHistory e ∧ eserver e = i ∧ eterm e = currentTerm i

invariant [HIBEP_log]
  ∀ x, ∀ n : Int, 1 ≤ n → n ≤ TSeq.len (logs x) → ∃ e, electionHistory e ∧ eterm e = (TSeq.nth (logs x) n).term ∧ TSeq.len (eentries e) < n ∧ ∀ k : Int, 1 ≤ k → k ≤ n → TSeq.nth (logs x) k = (if k ≤ TSeq.len (eentries e) then TSeq.nth (eentries e) k else ({ term := eterm e, kind := EntryKind.ValueEntry, val := 0 } : Entry))

invariant [HIBEP_dur]
  ∀ x, ∀ n : Int, 1 ≤ n → n ≤ TSeq.len (durLogEntries x) → ∃ e, electionHistory e ∧ eterm e = (TSeq.nth (durLogEntries x) n).term ∧ TSeq.len (eentries e) < n ∧ ∀ k : Int, 1 ≤ k → k ≤ n → TSeq.nth (durLogEntries x) k = (if k ≤ TSeq.len (eentries e) then TSeq.nth (eentries e) k else ({ term := eterm e, kind := EntryKind.ValueEntry, val := 0 } : Entry))

invariant [HIBEP_elec]
  ∀ e0, electionHistory e0 → ∀ n : Int, 1 ≤ n → n ≤ TSeq.len (eentries e0) → ∃ e, electionHistory e ∧ eterm e = (TSeq.nth (eentries e0) n).term ∧ TSeq.len (eentries e) < n ∧ ∀ k : Int, 1 ≤ k → k ≤ n → TSeq.nth (eentries e0) k = (if k ≤ TSeq.len (eentries e) then TSeq.nth (eentries e) k else ({ term := eterm e, kind := EntryKind.ValueEntry, val := 0 } : Entry))

invariant [HIBEH]
  ∀ e, electionHistory e → ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (eentries e) → (TSeq.nth (eentries e) k).term < eterm e

invariant [HIBTerm_log]
  ∀ s, ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs s) → (TSeq.nth (logs s) k).term ≤ currentTerm s

invariant [HIBTerm_dur]
  ∀ s, ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (durLogEntries s) → (TSeq.nth (durLogEntries s) k).term ≤ durTerm s

invariant [HIBCand]
  ∀ s, pcRole s = Candidate → ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs s) → (TSeq.nth (logs s) k).term < currentTerm s

invariant [HIBLeader]
  ∀ s, pcRole s = Leader → ∃ e, electionHistory e ∧ eserver e = s ∧ eterm e = currentTerm s ∧ TSeq.len (eentries e) ≤ TSeq.len (logs s) ∧ ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs s) → TSeq.nth (logs s) k = (if k ≤ TSeq.len (eentries e) then TSeq.nth (eentries e) k else ({ term := eterm e, kind := EntryKind.ValueEntry, val := 0 } : Entry))

invariant [HIBMsg]
  ∀ m, (TLA.BagMembership.contains m networkMessages ∨ TLA.BagMembership.contains m networkPending) → mtype m = MsgKind.AppendEntriesRequest →
    ∃ e, electionHistory e ∧ eterm e = mterm m ∧ eserver e = msource m ∧
    (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (mentries m) → TSeq.nth (mentries m) k = (if mprevLogIndex m + k ≤ TSeq.len (eentries e) then TSeq.nth (eentries e) (mprevLogIndex m + k) else ({ term := eterm e, kind := EntryKind.ValueEntry, val := 0 } : Entry))) ∧
    (mprevLogIndex m ≥ 1 → mprevLogTerm m = ((if mprevLogIndex m ≤ TSeq.len (eentries e) then TSeq.nth (eentries e) (mprevLogIndex m) else ({ term := eterm e, kind := EntryKind.ValueEntry, val := 0 } : Entry))).term)

invariant [HIBMax_log]
  ∀ s, pcRole s = Leader → (∀ x, ∀ n : Int, 1 ≤ n → n ≤ TSeq.len (logs x) → (TSeq.nth (logs x) n).term = currentTerm s → n ≤ TSeq.len (logs s))

invariant [HIBMax_dur]
  ∀ s, pcRole s = Leader → (∀ x, ∀ n : Int, 1 ≤ n → n ≤ TSeq.len (durLogEntries x) → (TSeq.nth (durLogEntries x) n).term = currentTerm s → n ≤ TSeq.len (logs s))

invariant [HIBMax_elec]
  ∀ s, pcRole s = Leader → (∀ e0, electionHistory e0 → ∀ n : Int, 1 ≤ n → n ≤ TSeq.len (eentries e0) → (TSeq.nth (eentries e0) n).term = currentTerm s → n ≤ TSeq.len (logs s))

invariant [HIBMax_msg]
  ∀ s, pcRole s = Leader → (∀ m, (TLA.BagMembership.contains m networkMessages ∨ TLA.BagMembership.contains m networkPending) → (mtype m = MsgKind.AppendEntriesRequest ∧ mterm m = currentTerm s) → mprevLogIndex m + TSeq.len (mentries m) ≤ TSeq.len (logs s))

invariant [HICH_term]
  ∀ c, commitHistory c → 0 ≤ cterm c

invariant [HICH_entries]
  ∀ c, commitHistory c → (∀ k : Int, 1 ≤ k → k ≤ TSeq.len (centries c) → ((TSeq.nth (centries c) k).kind = EntryKind.ValueEntry ∧ (TSeq.nth (centries c) k).val = 0 ∧ 0 ≤ (TSeq.nth (centries c) k).term))

invariant [HIK_term]
  ∀ v, ∀ t : Int, 0 ≤ t → t ≤ 10 → ∀ n : Int, 0 ≤ n → n ≤ 10 → ((((∃ l, pcRole l = Leader ∧ currentTerm l = t ∧ matchIndex l v ≥ n) ∨ (∃ m, TLA.BagMembership.contains m networkMessages ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (TLA.BagMembership.contains m networkMessages ∨ TLA.BagMembership.contains m networkPending) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = t ∧ mcommitIndex m ≥ n))) ∨ (∃ m, TLA.BagMembership.contains m networkPending ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n))) ∧ n ≥ 1) →
    t ≤ currentTerm v

invariant [HIK_elec]
  ∀ v, ∀ t : Int, 0 ≤ t → t ≤ 10 → ∀ n : Int, 0 ≤ n → n ≤ 10 → ((((∃ l, pcRole l = Leader ∧ currentTerm l = t ∧ matchIndex l v ≥ n) ∨ (∃ m, TLA.BagMembership.contains m networkMessages ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (TLA.BagMembership.contains m networkMessages ∨ TLA.BagMembership.contains m networkPending) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = t ∧ mcommitIndex m ≥ n))) ∨ (∃ m, TLA.BagMembership.contains m networkPending ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n))) ∧ n ≥ 1) →
    (∃ e, electionHistory e ∧ eterm e = t)

invariant [HIK_log]
  ∀ v, ∀ t : Int, 0 ≤ t → t ≤ 10 → ∀ n : Int, 0 ≤ n → n ≤ 10 → ((((∃ l, pcRole l = Leader ∧ currentTerm l = t ∧ matchIndex l v ≥ n) ∨ (∃ m, TLA.BagMembership.contains m networkMessages ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (TLA.BagMembership.contains m networkMessages ∨ TLA.BagMembership.contains m networkPending) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = t ∧ mcommitIndex m ≥ n))) ∨ (∃ m, TLA.BagMembership.contains m networkPending ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n))) ∧ n ≥ 1) →
    (∀ et, electionHistory et → eterm et = t → ((n ≤ TSeq.len (logs v) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (logs v) k) ∨ (∃ e2, electionHistory e2 ∧ eterm et < eterm e2 ∧ eterm e2 ≤ currentTerm v ∧ ¬ (n ≤ TSeq.len (eentries e2) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (eentries e2) k))))

invariant [HIKD_term]
  ∀ v, ∀ t : Int, 0 ≤ t → t ≤ 10 → ∀ n : Int, 0 ≤ n → n ≤ 10 → (((∃ l, pcRole l = Leader ∧ currentTerm l = t ∧ matchIndex l v ≥ n) ∨ (∃ m, TLA.BagMembership.contains m networkMessages ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (TLA.BagMembership.contains m networkMessages ∨ TLA.BagMembership.contains m networkPending) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = t ∧ mcommitIndex m ≥ n))) ∧ n ≥ 1) →
    t ≤ durTerm v

invariant [HIKD_log]
  ∀ v, ∀ t : Int, 0 ≤ t → t ≤ 10 → ∀ n : Int, 0 ≤ n → n ≤ 10 → (((∃ l, pcRole l = Leader ∧ currentTerm l = t ∧ matchIndex l v ≥ n) ∨ (∃ m, TLA.BagMembership.contains m networkMessages ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = t ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (TLA.BagMembership.contains m networkMessages ∨ TLA.BagMembership.contains m networkPending) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = t ∧ mcommitIndex m ≥ n))) ∧ n ≥ 1) →
    (∀ et, electionHistory et → eterm et = t → ((n ≤ TSeq.len (durLogEntries v) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (durLogEntries v) k) ∨ (∃ e2, electionHistory e2 ∧ eterm et < eterm e2 ∧ eterm e2 ≤ durTerm v ∧ ¬ (n ≤ TSeq.len (eentries e2) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (eentries e2) k))))

invariant [HIEL]
  ∀ e, electionHistory e → (∃ Q : serverSet, (∀ s, FinSet.mem s Q → FinSet.mem s initServer) ∧ FinSet.card Q * 2 > FinSet.card initServer ∧ ∀ v, FinSet.mem v Q → durTerm v ≥ eterm e ∧
    (∀ et, electionHistory et → ∀ n : Int, 0 ≤ n → n ≤ 10 →
      (eterm et < eterm e ∧ n > TSeq.len (eentries et) ∧ (((∃ l, pcRole l = Leader ∧ currentTerm l = eterm et ∧ matchIndex l v ≥ n) ∨ (∃ m, TLA.BagMembership.contains m networkMessages ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = eterm et ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (TLA.BagMembership.contains m networkMessages ∨ TLA.BagMembership.contains m networkPending) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = eterm et ∧ mcommitIndex m ≥ n))) ∨ (∃ m, TLA.BagMembership.contains m networkPending ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = eterm et ∧ mmatchIndex m ≥ n)))) →
      ((n ≤ TSeq.len (eentries e) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (eentries e) k) ∨ (∃ e2, electionHistory e2 ∧ eterm et < eterm e2 ∧ eterm e2 ≤ eterm e - 1 ∧ ¬ (n ≤ TSeq.len (eentries e2) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (eentries e2) k)))))

invariant [HIVG]
  ∀ c v, (pcRole c = Candidate ∧ (FinSet.mem v (votesGranted c) ∨ (∃ m, (TLA.BagMembership.contains m networkMessages ∨ TLA.BagMembership.contains m networkPending) ∧ (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) ∧ msource m = v ∧ mdest m = c ∧ mterm m = currentTerm c))) →
    ∀ et, electionHistory et → ∀ n : Int, 0 ≤ n → n ≤ 10 →
      (eterm et < currentTerm c ∧ n > TSeq.len (eentries et) ∧ (((∃ l, pcRole l = Leader ∧ currentTerm l = eterm et ∧ matchIndex l v ≥ n) ∨ (∃ m, TLA.BagMembership.contains m networkMessages ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = eterm et ∧ mmatchIndex m ≥ n)) ∨ (∃ m, (TLA.BagMembership.contains m networkMessages ∨ TLA.BagMembership.contains m networkPending) ∧ (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat ∧ mdest m = v ∧ mterm m = eterm et ∧ mcommitIndex m ≥ n))) ∨ (∃ m, TLA.BagMembership.contains m networkPending ∧ (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ msource m = v ∧ mterm m = eterm et ∧ mmatchIndex m ≥ n)))) →
      ((n ≤ TSeq.len (logs c) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (logs c) k) ∨ (∃ e2, electionHistory e2 ∧ eterm et < eterm e2 ∧ eterm e2 ≤ currentTerm c ∧ ¬ (n ≤ TSeq.len (eentries e2) ∧ ∀ k : Int, 1 ≤ k → k ≤ n → (if k ≤ TSeq.len (eentries et) then TSeq.nth (eentries et) k else ({ term := eterm et, kind := EntryKind.ValueEntry, val := 0 } : Entry)) = TSeq.nth (eentries e2) k)))

invariant [HIRQ_lastTerm]
  ∀ m, (TLA.BagMembership.contains m networkMessages ∨ TLA.BagMembership.contains m networkPending) → (mtype m = MsgKind.RequestVoteRequest ∧ pcRole (msource m) = Candidate ∧ currentTerm (msource m) = mterm m) → mlastLogTerm m = lastTermOf (logs (msource m))

invariant [HIRQ_lastIndex]
  ∀ m, (TLA.BagMembership.contains m networkMessages ∨ TLA.BagMembership.contains m networkPending) → (mtype m = MsgKind.RequestVoteRequest ∧ pcRole (msource m) = Candidate ∧ currentTerm (msource m) = mterm m) → mlastLogIndex m = TSeq.len (logs (msource m))

invariant [HIC2]
  ∀ c, commitHistory c → ∃ e, electionHistory e ∧ eterm e = cterm c ∧ ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (centries c) → TSeq.nth (centries c) k = (if k ≤ TSeq.len (eentries e) then TSeq.nth (eentries e) k else ({ term := eterm e, kind := EntryKind.ValueEntry, val := 0 } : Entry))

invariant [HILC]
  ∀ c, commitHistory c → ∀ e, electionHistory e → cterm c < eterm e → isPrefixSeq (centries c) (eentries e)

invariant [HICov]
  ∀ c, commitHistory c → TSeq.len (centries c) ≥ 1 → ∃ c2, commitHistory c2 ∧ (TSeq.len (centries c2) ≥ 1 ∧ (TSeq.nth (centries c2) (TSeq.len (centries c2))).term = cterm c2) ∧ cterm c2 ≤ cterm c ∧ isPrefixSeq (centries c) (centries c2)

invariant [HIC4_log_len]
  ∀ i, commitIndex i ≤ TSeq.len (logs i)

invariant [HIC4_log_commit]
  ∀ i, (commitIndex i ≥ 1 → ∃ c, commitHistory c ∧ (TSeq.len (centries c) ≥ 1 ∧ (TSeq.nth (centries c) (TSeq.len (centries c))).term = cterm c) ∧ cterm c ≤ currentTerm i ∧ commitIndex i ≤ TSeq.len (centries c) ∧ ∀ k : Int, 1 ≤ k → k ≤ commitIndex i → TSeq.nth (logs i) k = TSeq.nth (centries c) k)

invariant [HIC4_dur_len]
  ∀ i, durCommitIndex i ≤ TSeq.len (durLogEntries i)

invariant [HIC4_dur_commit]
  ∀ i, (durCommitIndex i ≥ 1 → ∃ c, commitHistory c ∧ (TSeq.len (centries c) ≥ 1 ∧ (TSeq.nth (centries c) (TSeq.len (centries c))).term = cterm c) ∧ cterm c ≤ durTerm i ∧ durCommitIndex i ≤ TSeq.len (centries c) ∧ ∀ k : Int, 1 ≤ k → k ≤ durCommitIndex i → TSeq.nth (durLogEntries i) k = TSeq.nth (centries c) k)

invariant [HIAEC]
  ∀ m, (TLA.BagMembership.contains m networkMessages ∨ TLA.BagMembership.contains m networkPending) → (mtype m = MsgKind.AppendEntriesRequest ∧ mcommitIndex m ≥ 1) →
    ∃ c, commitHistory c ∧ (TSeq.len (centries c) ≥ 1 ∧ (TSeq.nth (centries c) (TSeq.len (centries c))).term = cterm c) ∧ cterm c ≤ mterm m ∧ mcommitIndex m ≤ TSeq.len (centries c)

invariant [HIHb_prev]
  ∀ m, (TLA.BagMembership.contains m networkMessages ∨ TLA.BagMembership.contains m networkPending) → (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat) → mprevLogIndex m = 0

invariant [HIHb_entries]
  ∀ m, (TLA.BagMembership.contains m networkMessages ∨ TLA.BagMembership.contains m networkPending) → (mtype m = MsgKind.AppendEntriesRequest ∧ msubtype m = SubKind.Heartbeat) → TSeq.len (mentries m) = 0

invariant [HIQC]
  ∀ c, commitHistory c → (TSeq.len (centries c) ≥ 1 ∧ (TSeq.nth (centries c) (TSeq.len (centries c))).term = cterm c) → (∃ Q : serverSet, (∀ s, FinSet.mem s Q → FinSet.mem s initServer) ∧ FinSet.card Q * 2 > FinSet.card initServer ∧ ∀ k, FinSet.mem k Q →
    durTerm k ≥ cterm c ∧ isPrefixSeq (centries c) (logs k) ∧ isPrefixSeq (centries c) (durLogEntries k) ∧
    ∀ c2, ((pcRole c2 = Candidate ∧ (FinSet.mem k (votesGranted c2) ∨ (∃ m, (TLA.BagMembership.contains m networkMessages ∨ TLA.BagMembership.contains m networkPending) ∧ (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true) ∧ msource m = k ∧ mdest m = c2 ∧ mterm m = currentTerm c2))) ∧ currentTerm c2 > cterm c) → isPrefixSeq (centries c) (logs c2))

invariant [HIAck]
  ∀ m, (TLA.BagMembership.contains m networkMessages ∨ TLA.BagMembership.contains m networkPending) → (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true) →
    ∃ e, electionHistory e ∧ eterm e = mterm m ∧ eserver e = mdest m

invariant [HIDL_term]
  ∀ l, pcRole l = Leader → durTerm l = currentTerm l

invariant [HIDL_prefix]
  ∀ l, pcRole l = Leader → isPrefixSeq (durLogEntries l) (logs l)

invariant [HIDL_commit]
  ∀ l, pcRole l = Leader → commitIndex l ≤ TSeq.len (durLogEntries l)

invariant [HIDL_match]
  ∀ l, pcRole l = Leader → (∀ k, matchIndex l k ≤ TSeq.len (durLogEntries l))

invariant [HIDL_commitHist]
  ∀ l, pcRole l = Leader → (∀ c, commitHistory c → cterm c = currentTerm l → TSeq.len (centries c) ≤ TSeq.len (durLogEntries l))

invariant [HIDL_elecHist]
  ∀ l, pcRole l = Leader → (∀ e, electionHistory e → eterm e = currentTerm l → TSeq.len (eentries e) ≤ TSeq.len (durLogEntries l))

invariant [HIDL_aeCommit]
  ∀ l, pcRole l = Leader → (∀ m, (TLA.BagMembership.contains m networkMessages ∨ TLA.BagMembership.contains m networkPending) → (mtype m = MsgKind.AppendEntriesRequest ∧ mterm m = currentTerm l ∧ msource m = l) → mcommitIndex m ≤ commitIndex l)

invariant [HIDL_aeSent]
  ∀ l, pcRole l = Leader → (∀ m, TLA.BagMembership.contains m networkMessages → (mtype m = MsgKind.AppendEntriesRequest ∧ mterm m = currentTerm l ∧ msource m = l) → mprevLogIndex m + TSeq.len (mentries m) ≤ TSeq.len (durLogEntries l))

invariant [HIDL_ackSent]
  ∀ l, pcRole l = Leader → (∀ m, TLA.BagMembership.contains m networkMessages → (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ mterm m = currentTerm l ∧ mdest m = l) → mmatchIndex m ≤ TSeq.len (durLogEntries l))

invariant [HIDL_ackPending]
  ∀ l, pcRole l = Leader → (∀ m, TLA.BagMembership.contains m networkPending → (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true ∧ mterm m = currentTerm l ∧ mdest m = l) → mmatchIndex m ≤ TSeq.len (durLogEntries l) ∨ (msource m = l ∧ mmatchIndex m ≤ TSeq.len (logs l)))

invariant [ModelDomains_pendingConfChangeIndex]
  ∀ i, 0 ≤ pendingConfChangeIndex i

invariant [ModelDomains_reconfigCount]
  0 ≤ reconfigCount

