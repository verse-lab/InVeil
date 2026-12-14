invariant [HRTypeOK_currentTerm]
  ∀ s : server, 0 ≤ currentTerm s

-- HRTypeOK_log, split: each clause below is one conjunct of the source clause.
invariant [HRTypeOK_log_term]
  ∀ s : server, ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs s) → 0 ≤ entryTerm (TSeq.nth (logs s) k)

invariant [HRTypeOK_log_value]
  ∀ s : server, ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs s) → (isValue (entryValue (TSeq.nth (logs s) k)) ∨ entryValue (TSeq.nth (logs s) k) = NilValue)

invariant [HRTypeOK_commitIndex]
  ∀ s : server, 0 ≤ commitIndex s

invariant [HRTypeOK_nextIndex]
  ∀ s t : server, 1 ≤ nextIndex s t

invariant [HRTypeOK_matchIndex]
  ∀ s t : server, 0 ≤ matchIndex s t

invariant [HRTypeOK_messages]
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
        mentries m = TSeq.empty ∧ mcommitIndex m = 0)

-- `messages` is a bag: its counts are naturals (positive on its domain).
invariant [HRTypeOK_messages_bag]
  ∀ m : message, 0 ≤ messages m

invariant [HRTypeOK_committedConfigIndex]
  ∀ s : server, 0 ≤ committedConfigIndex s

invariant [HRTypeOK_latestConfigIndex]
  ∀ s : server, 0 ≤ latestConfigIndex s

invariant [HRTypeOK_persistedTerm]
  ∀ s : server, 0 ≤ persistedTerm s

invariant [HRTypeOK_persistedVoteTerm]
  ∀ s : server, 0 ≤ persistedVoteTerm s

invariant [HRTypeOK_pendingVote]
  ∀ s : server, (pendingVoteDef s ∧ 0 ≤ pendingVoteTerm s) ∨
    (¬ pendingVoteDef s ∧ pendingVoteCand s = nilServer ∧ pendingVoteTerm s = 0)

-- HRInvHist, split: each clause below is one conjunct of the source clause.
invariant [HRInvHist_election_term]
  ∀ e : electionRec, electionHistory e → 0 ≤ eterm e

invariant [HRInvHist_election_entry_term]
  ∀ e : electionRec, electionHistory e → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (eentries e) → 0 ≤ entryTerm (TSeq.nth (eentries e) j)

invariant [HRInvHist_election_entry_value]
  ∀ e : electionRec, electionHistory e → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (eentries e) → (isValue (entryValue (TSeq.nth (eentries e) j)) ∨ entryValue (TSeq.nth (eentries e) j) = NilValue)

invariant [HRInvHist_commit_term]
  ∀ c : commitRec, commitHistory c → 0 ≤ cterm c

invariant [HRInvHist_commit_entry_term]
  ∀ c : commitRec, commitHistory c → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (centries c) → 0 ≤ entryTerm (TSeq.nth (centries c) j)

invariant [HRInvHist_commit_entry_value]
  ∀ c : commitRec, commitHistory c → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (centries c) → (isValue (entryValue (TSeq.nth (centries c) j)) ∨ entryValue (TSeq.nth (centries c) j) = NilValue)

-- HRInvTerm, split: each clause below is one conjunct of the source clause.
invariant [HRInvTerm_persisted]
  ∀ s : server, currentTerm s = persistedTerm s

invariant [HRInvTerm_vote_term]
  ∀ s : server, persistedVoteTerm s ≤ currentTerm s

invariant [HRInvTerm_pending_le]
  ∀ s : server, pendingVoteDef s → pendingVoteTerm s ≤ currentTerm s

invariant [HRInvTerm_pending_gt]
  ∀ s : server, pendingVoteDef s → persistedVoteTerm s < pendingVoteTerm s

invariant [HRInvTerm_pending_eq]
  ∀ s : server, pendingVoteDef s → pendingVoteTerm s = currentTerm s → (votedForDef s ∧ votedFor s = pendingVoteCand s)

invariant [HRInvTerm_pending_lt]
  ∀ s : server, pendingVoteDef s → pendingVoteTerm s < currentTerm s → ¬ votedForDef s

invariant [HRInvTerm_nonfollower_vote]
  ∀ s : server, pcRole s ≠ Follower → (votedForDef s ∧ votedFor s = s)

invariant [HRInvTerm_nonfollower_pending]
  ∀ s : server, pcRole s ≠ Follower → ¬ pendingVoteDef s

invariant [HRInvTerm_nonfollower_term]
  ∀ s : server, pcRole s ≠ Follower → currentTerm s ≥ 1

-- HRInvMsgTerm, split: each clause below is one conjunct of the source clause.
invariant [HRInvMsgTerm_term]
  ∀ m : message, 0 < messages m → mterm m ≤ currentTerm (msource m)

invariant [HRInvMsgTerm_source_dest]
  ∀ m : message, 0 < messages m → msource m ≠ mdest m

invariant [HRInvMsgTerm_rv_last_term]
  ∀ m : message, 0 < messages m →
      (mtype m = MsgKind.RequestVoteRequest ∧ pcRole (msource m) = Candidate ∧ mterm m = currentTerm (msource m)) →
      mlastLogTerm m = (if TSeq.len (logs (msource m)) > 0 then entryTerm (TSeq.nth (logs (msource m)) (TSeq.len (logs (msource m)))) else 0)

invariant [HRInvMsgTerm_rv_last_index]
  ∀ m : message, 0 < messages m →
      (mtype m = MsgKind.RequestVoteRequest ∧ pcRole (msource m) = Candidate ∧ mterm m = currentTerm (msource m)) →
      mlastLogIndex m = TSeq.len (logs (msource m))

invariant [HRInvMsgTerm_ae_success]
  ∀ m : message, 0 < messages m →
      (mtype m = MsgKind.AppendEntriesResponse ∧ msuccess m = true) → ∃ e : electionRec, electionHistory e ∧ eserver e = mdest m ∧ eterm e = mterm m

-- HRInvVote, split: each clause below is one conjunct of the source clause.
invariant [HRInvVote_sent_term]
  ∀ (v c : server) (T : Int), 0 ≤ T → ((∃ m : message, 0 < messages m ∧ (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true ∧
            msource m = v ∧ mdest m = c) ∧ mterm m = T) ∨
          (pcRole c ≠ Follower ∧ currentTerm c = T ∧ FinSet.mem v (votesGranted c))) →
      T ≤ currentTerm c

invariant [HRInvVote_sent_locked]
  ∀ (v c : server) (T : Int), 0 ≤ T → ((∃ m : message, 0 < messages m ∧ (mtype m = MsgKind.RequestVoteResponse ∧ mvoteGranted m = true ∧
            msource m = v ∧ mdest m = c) ∧ mterm m = T) ∨
          (pcRole c ≠ Follower ∧ currentTerm c = T ∧ FinSet.mem v (votesGranted c))) →
      currentTerm v > T ∨ (currentTerm v = T ∧ (votedForDef v ∧ votedFor v = c) ∧ persistedVoteTerm v = T ∧ (persistedVotedForDef v ∧ persistedVotedFor v = c))

invariant [HRInvVote_pending_cand]
  ∀ v : server, pendingVoteDef v → pendingVoteCand v ≠ v

invariant [HRInvVote_pending_term]
  ∀ v : server, pendingVoteDef v → pendingVoteTerm v ≤ currentTerm (pendingVoteCand v)

invariant [HRInvVote_unique]
  ∀ (v c1 c2 : server) (T : Int), 0 ≤ T → (((∃ m1 : message, 0 < messages m1 ∧ (mtype m1 = MsgKind.RequestVoteResponse ∧ mvoteGranted m1 = true ∧
            msource m1 = v ∧ mdest m1 = c1) ∧ mterm m1 = T) ∨
          (pcRole c1 ≠ Follower ∧ currentTerm c1 = T ∧ FinSet.mem v (votesGranted c1))) ∨
          (pendingVoteDef v ∧ pendingVoteCand v = c1 ∧ pendingVoteTerm v = T)) →
      (((∃ m2 : message, 0 < messages m2 ∧ (mtype m2 = MsgKind.RequestVoteResponse ∧ mvoteGranted m2 = true ∧
            msource m2 = v ∧ mdest m2 = c2) ∧ mterm m2 = T) ∨
          (pcRole c2 ≠ Follower ∧ currentTerm c2 = T ∧ FinSet.mem v (votesGranted c2))) ∨
          (pendingVoteDef v ∧ pendingVoteCand v = c2 ∧ pendingVoteTerm v = T)) → c1 = c2

-- HRInvElectQ, split: each clause below is one conjunct of the source clause.
invariant [HRInvElectQ_quorum]
  ∀ e : electionRec, electionHistory e →
      ∃ Q : serverSet, (∀ x : server, FinSet.mem x Q → FinSet.mem x (configAt allServers (eentries e) (lastConfigIndex (eentries e)))) ∧ FinSet.card Q * 2 > FinSet.card (configAt allServers (eentries e) (lastConfigIndex (eentries e))) ∧
        ∀ v : server, FinSet.mem v Q → ((currentTerm v > eterm e ∨ (currentTerm v = eterm e ∧ (votedForDef v ∧ votedFor v = eserver e) ∧ persistedVoteTerm v = eterm e ∧ (persistedVotedForDef v ∧ persistedVotedFor v = eserver e))) ∧
        ∀ c2 : server, (((∃ mv : message, 0 < messages mv ∧ (mtype mv = MsgKind.RequestVoteResponse ∧ mvoteGranted mv = true ∧
            msource mv = v ∧ mdest mv = c2) ∧ mterm mv = eterm e) ∨
          (pcRole c2 ≠ Follower ∧ currentTerm c2 = eterm e ∧ FinSet.mem v (votesGranted c2))) ∨
          (pendingVoteDef v ∧ pendingVoteCand v = c2 ∧ pendingVoteTerm v = eterm e)) → c2 = eserver e)

invariant [HRInvElectQ_term_pos]
  ∀ e : electionRec, electionHistory e → eterm e ≥ 1

invariant [HRInvElectQ_term_le]
  ∀ e : electionRec, electionHistory e → eterm e ≤ currentTerm (eserver e)

invariant [HRInvElectQ_not_candidate]
  ∀ e : electionRec, electionHistory e → currentTerm (eserver e) = eterm e → pcRole (eserver e) ≠ Candidate

invariant [HRInvElectU]
  ∀ a b : electionRec, electionHistory a → electionHistory b → eterm a = eterm b → a = b

-- HRInvLeader, split: each clause below is one conjunct of the source clause.
invariant [HRInvLeader_elected]
  ∀ s : server, pcRole s = Leader →
      ∃ e : electionRec, electionHistory e ∧ eserver e = s ∧ eterm e = currentTerm s

invariant [HRInvLeader_next]
  ∀ s : server, pcRole s = Leader →
      ∀ j : server, nextIndex s j ≤ TSeq.len (logs s) + 1

invariant [HRInvLeader_match]
  ∀ s : server, pcRole s = Leader →
      ∀ j : server, matchIndex s j ≤ TSeq.len (logs s)

invariant [HRInvLeader_response]
  ∀ s : server, pcRole s = Leader →
      ∀ m : message, 0 < messages m →
        (mtype m = MsgKind.AppendEntriesResponse ∧ mdest m = s ∧ mterm m = currentTerm s ∧ msuccess m = true) →
        mmatchIndex m ≤ TSeq.len (logs s)

invariant [HRInvLeader_commit]
  ∀ s : server, pcRole s = Leader →
      ∀ a : commitRec, commitHistory a → TSeq.len (centries a) > 0 → entryTerm (TSeq.nth (centries a) (TSeq.len (centries a))) = cterm a →
        cterm a = currentTerm s → TSeq.len (centries a) ≤ commitIndex s

invariant [HRInvLeader_config]
  ∀ s : server, pcRole s = Leader →
      ∀ p : Int, 1 ≤ p → p ≤ TSeq.len (logs s) →
        (entryKind (TSeq.nth (logs s) p) = EntryKind.ConfigEntry ∧ entryTerm (TSeq.nth (logs s) p) = currentTerm s ∧
          p ≠ latestConfigIndex s) → p ≤ commitIndex s

invariant [HRInvEP]
  ∀ L : logSeq, ((∃ s0 : server, L = logs s0) ∨ (∃ e0 : electionRec, electionHistory e0 ∧ L = eentries e0) ∨
          (∃ c0 : commitRec, commitHistory c0 ∧ L = centries c0)) →
      ∀ n : Int, 1 ≤ n → n ≤ TSeq.len L →
        ∃ e : electionRec, electionHistory e ∧ eterm e = entryTerm (TSeq.nth L n) ∧
          TSeq.len (eentries e) < n ∧ (TSeq.len (eentries e) ≤ TSeq.len L ∧ ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (eentries e) → TSeq.nth (eentries e) j = TSeq.nth L j) ∧
          ∀ j : Int, TSeq.len (eentries e) + 1 ≤ j → j ≤ n → entryTerm (TSeq.nth L j) = entryTerm (TSeq.nth L n)

invariant [HRInvMsgOK]
  ∀ m : message, 0 < messages m → mtype m = MsgKind.AppendEntriesRequest →
      ∃ e : electionRec, electionHistory e ∧
        eserver e = msource m ∧ eterm e = mterm m ∧
        (∀ j : Int, 1 ≤ j → j ≤ TSeq.len (mentries m) →
          if mprevLogIndex m + j ≤ TSeq.len (eentries e)
          then TSeq.nth (mentries m) j = TSeq.nth (eentries e) (mprevLogIndex m + j)
          else entryTerm (TSeq.nth (mentries m) j) = mterm m) ∧
        mprevLogTerm m = (if mprevLogIndex m = 0 then 0 else (if mprevLogIndex m ≤ TSeq.len (eentries e) then entryTerm (TSeq.nth (eentries e) (mprevLogIndex m)) else mterm m)) ∧
        mcommitIndex m ≤ mprevLogIndex m + TSeq.len (mentries m) ∧
        (mcommitIndex m > 0 →
          ∃ a : commitRec, commitHistory a ∧ TSeq.len (centries a) > 0 ∧ entryTerm (TSeq.nth (centries a) (TSeq.len (centries a))) = cterm a ∧ cterm a ≤ mterm m ∧ TSeq.len (centries a) = mcommitIndex m ∧
            entryTerm (TSeq.nth (centries a) (mcommitIndex m)) = (if mcommitIndex m ≤ TSeq.len (eentries e) then entryTerm (TSeq.nth (eentries e) (mcommitIndex m)) else mterm m))

invariant [HRInvTU]
  ∀ n : Int, 0 ≤ n → ∀ x : logEntry,
      ((∃ Lx : logSeq, ((∃ sx : server, Lx = logs sx) ∨ (∃ ex : electionRec, electionHistory ex ∧ Lx = eentries ex) ∨
          (∃ cx : commitRec, commitHistory cx ∧ Lx = centries cx)) ∧ 1 ≤ n ∧ n ≤ TSeq.len Lx ∧ TSeq.nth Lx n = x) ∨
        (∃ mx : message, 0 < messages mx ∧ mtype mx = MsgKind.AppendEntriesRequest ∧ ∃ jx : Int, 1 ≤ jx ∧ jx ≤ TSeq.len (mentries mx) ∧
          n = mprevLogIndex mx + jx ∧ TSeq.nth (mentries mx) jx = x)) → ∀ y : logEntry,
      ((∃ Ly : logSeq, ((∃ sy : server, Ly = logs sy) ∨ (∃ ey : electionRec, electionHistory ey ∧ Ly = eentries ey) ∨
          (∃ cy : commitRec, commitHistory cy ∧ Ly = centries cy)) ∧ 1 ≤ n ∧ n ≤ TSeq.len Ly ∧ TSeq.nth Ly n = y) ∨
        (∃ my : message, 0 < messages my ∧ mtype my = MsgKind.AppendEntriesRequest ∧ ∃ jy : Int, 1 ≤ jy ∧ jy ≤ TSeq.len (mentries my) ∧
          n = mprevLogIndex my + jy ∧ TSeq.nth (mentries my) jy = y)) →
      entryTerm x = entryTerm y → x = y

-- HRInvLRef, split: each clause below is one conjunct of the source clause.
invariant [HRInvLRef_prefix_len]
  ∀ e : electionRec, electionHistory e → currentTerm (eserver e) = eterm e →
      TSeq.len (eentries e) ≤ TSeq.len (logs (eserver e))

invariant [HRInvLRef_prefix_entry]
  ∀ e : electionRec, electionHistory e → currentTerm (eserver e) = eterm e →
      ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (eentries e) → TSeq.nth (eentries e) j = TSeq.nth (logs (eserver e)) j

invariant [HRInvLRef_suffix_term]
  ∀ e : electionRec, electionHistory e → currentTerm (eserver e) = eterm e →
      ∀ j : Int, TSeq.len (eentries e) + 1 ≤ j → j ≤ TSeq.len (logs (eserver e)) → entryTerm (TSeq.nth (logs (eserver e)) j) = eterm e

invariant [HRInvLRef_in_pe]
  ∀ e : electionRec, electionHistory e → currentTerm (eserver e) = eterm e →
      ∀ n : Int, 0 ≤ n → ∀ x : logEntry,
        ((∃ Lx : logSeq, ((∃ sx : server, Lx = logs sx) ∨ (∃ ex : electionRec, electionHistory ex ∧ Lx = eentries ex) ∨
          (∃ cx : commitRec, commitHistory cx ∧ Lx = centries cx)) ∧ 1 ≤ n ∧ n ≤ TSeq.len Lx ∧ TSeq.nth Lx n = x) ∨
        (∃ mx : message, 0 < messages mx ∧ mtype mx = MsgKind.AppendEntriesRequest ∧ ∃ jx : Int, 1 ≤ jx ∧ jx ≤ TSeq.len (mentries mx) ∧
          n = mprevLogIndex mx + jx ∧ TSeq.nth (mentries mx) jx = x)) →
        entryTerm x = eterm e → n ≤ TSeq.len (logs (eserver e))

invariant [HRInvLRef_messages]
  ∀ e : electionRec, electionHistory e → currentTerm (eserver e) = eterm e →
      ∀ m : message, 0 < messages m → mtype m = MsgKind.AppendEntriesRequest → mterm m = eterm e →
        mprevLogIndex m + TSeq.len (mentries m) ≤ TSeq.len (logs (eserver e))

-- HRInvTermBnd, split: each clause below is one conjunct of the source clause.
invariant [HRInvTermBnd_log]
  ∀ s : server, ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (logs s) → entryTerm (TSeq.nth (logs s) j) ≤ currentTerm s

invariant [HRInvTermBnd_candidate]
  ∀ s : server, pcRole s = Candidate → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (logs s) →
      entryTerm (TSeq.nth (logs s) j) < currentTerm s

invariant [HRInvTermBnd_election]
  ∀ e : electionRec, electionHistory e → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (eentries e) →
      entryTerm (TSeq.nth (eentries e) j) < eterm e

invariant [HRInvTermBnd_commit]
  ∀ c : commitRec, commitHistory c → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (centries c) →
      entryTerm (TSeq.nth (centries c) j) ≤ cterm c

invariant [HRInvCI]
  ∀ s : server, commitIndex s > 0 →
      ∃ a : commitRec, commitHistory a ∧ TSeq.len (centries a) > 0 ∧ entryTerm (TSeq.nth (centries a) (TSeq.len (centries a))) = cterm a ∧ cterm a ≤ currentTerm s ∧
        TSeq.len (centries a) = commitIndex s ∧ (TSeq.len (centries a) ≤ TSeq.len (logs s) ∧ ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (centries a) → TSeq.nth (centries a) j = TSeq.nth (logs s) j)

-- HRInvCRec, split: each clause below is one conjunct of the source clause.
invariant [HRInvCRec_anchored]
  ∀ c : commitRec, commitHistory c → ∃ a : commitRec, commitHistory a ∧ TSeq.len (centries a) > 0 ∧ entryTerm (TSeq.nth (centries a) (TSeq.len (centries a))) = cterm a ∧ cterm a ≤ cterm c ∧ centries a = centries c

invariant [HRInvCRec_term]
  ∀ c : commitRec, commitHistory c → cterm c ≤ currentTerm (cserver c)

-- HRInvLC, split: each clause below is one conjunct of the source clause.
invariant [HRInvLC_len]
  ∀ a : commitRec, commitHistory a → TSeq.len (centries a) > 0 → entryTerm (TSeq.nth (centries a) (TSeq.len (centries a))) = cterm a →
      ∀ e : electionRec, electionHistory e → cterm a < eterm e →
      TSeq.len (centries a) ≤ TSeq.len (eentries e)

invariant [HRInvLC_entry]
  ∀ a : commitRec, commitHistory a → TSeq.len (centries a) > 0 → entryTerm (TSeq.nth (centries a) (TSeq.len (centries a))) = cterm a →
      ∀ e : electionRec, electionHistory e → cterm a < eterm e →
      ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (centries a) → TSeq.nth (centries a) j = TSeq.nth (eentries e) j

-- HRInvCEP, split: each clause below is one conjunct of the source clause.
invariant [HRInvCEP_len]
  ∀ c : commitRec, commitHistory c → TSeq.len (centries c) ≤ TSeq.len (logs (cserver c))

invariant [HRInvCEP_entry]
  ∀ c : commitRec, commitHistory c → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (centries c) → TSeq.nth (centries c) j = TSeq.nth (logs (cserver c)) j

invariant [HRInvHolder]
  ∀ a : commitRec, commitHistory a → TSeq.len (centries a) > 0 → entryTerm (TSeq.nth (centries a) (TSeq.len (centries a))) = cterm a →
      ∃ Q C : serverSet, (∀ y : server, FinSet.mem y Q → FinSet.mem y C) ∧ FinSet.card Q * 2 > FinSet.card C ∧
        (C = configAt allServers (centries a) (lastConfigIndex (centries a)) ∨ ((∃ x : server, (¬ FinSet.mem x (configAt allServers (centries a) (lastConfigIndex (centries a))) ∧ C = FinSet.insert x (configAt allServers (centries a) (lastConfigIndex (centries a)))) ∨
          (FinSet.mem x (configAt allServers (centries a) (lastConfigIndex (centries a))) ∧ C = FinSet.remove x (configAt allServers (centries a) (lastConfigIndex (centries a))))) ∧
        ∃ a2 : commitRec, commitHistory a2 ∧ TSeq.len (centries a2) > 0 ∧ entryTerm (TSeq.nth (centries a2) (TSeq.len (centries a2))) = cterm a2 ∧ cterm a2 = cterm a ∧ (TSeq.len (centries a2) ≤ TSeq.len (centries a) ∧ ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (centries a2) → TSeq.nth (centries a2) j = TSeq.nth (centries a) j) ∧
          TSeq.len (centries a2) < TSeq.len (centries a) ∧
          (∀ k : Int, TSeq.len (centries a2) + 1 ≤ k → k ≤ TSeq.len (centries a) → entryKind (TSeq.nth (centries a) k) ≠ EntryKind.ConfigEntry) ∧
          ∃ p : Int, 0 ≤ p ∧ TSeq.len (centries a) < p ∧
            (∀ r : Int, 0 ≤ r → ∀ z : logEntry,
              ((∃ Lz : logSeq, ((∃ sz : server, Lz = logs sz) ∨ (∃ ez : electionRec, electionHistory ez ∧ Lz = eentries ez) ∨
          (∃ cz : commitRec, commitHistory cz ∧ Lz = centries cz)) ∧ 1 ≤ r ∧ r ≤ TSeq.len Lz ∧ TSeq.nth Lz r = z) ∨
        (∃ mz : message, 0 < messages mz ∧ mtype mz = MsgKind.AppendEntriesRequest ∧ ∃ jz : Int, 1 ≤ jz ∧ jz ≤ TSeq.len (mentries mz) ∧
          r = mprevLogIndex mz + jz ∧ TSeq.nth (mentries mz) jz = z)) → entryTerm z = cterm a →
                ((TSeq.len (centries a2) < r ∧ r < p) → entryKind z ≠ EntryKind.ConfigEntry) ∧
                (r = p → (entryKind z = EntryKind.ConfigEntry ∧ entryConfig z = C))) ∧
            ∀ e : electionRec, electionHistory e → (eterm e = cterm a ∧ currentTerm (eserver e) = cterm a) →
              p ≤ TSeq.len (logs (eserver e)))) ∧
        ∀ v : server, FinSet.mem v Q →
          (currentTerm v ≥ cterm a ∧ (TSeq.len (centries a) ≤ TSeq.len (logs v) ∧ ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (centries a) → TSeq.nth (centries a) j = TSeq.nth (logs v) j)) ∧
          ∀ c : server, (pcRole c = Candidate ∧ currentTerm c > cterm a ∧ (((∃ mv : message, 0 < messages mv ∧ (mtype mv = MsgKind.RequestVoteResponse ∧ mvoteGranted mv = true ∧
            msource mv = v ∧ mdest mv = c) ∧ mterm mv = currentTerm c) ∨
          (pcRole c ≠ Follower ∧ currentTerm c = currentTerm c ∧ FinSet.mem v (votesGranted c))) ∨
          (pendingVoteDef v ∧ pendingVoteCand v = c ∧ pendingVoteTerm v = currentTerm c))) →
            (TSeq.len (centries a) ≤ TSeq.len (logs c) ∧ ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (centries a) → TSeq.nth (centries a) j = TSeq.nth (logs c) j)

-- HRInvAck, split: each clause below is one conjunct of the source clause.
invariant [HRInvAck_log_term]
  ∀ l : server, ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs l) →
      (pcRole l = Leader ∧ 1 ≤ k ∧ k ≤ TSeq.len (logs l) ∧ entryTerm (TSeq.nth (logs l) k) = currentTerm l) →
      ∀ v : server, (matchIndex l v ≥ k ∨ ∃ m : message, 0 < messages m ∧ mtype m = MsgKind.AppendEntriesResponse ∧
          msubtype m = SubKind.Replicate ∧ msuccess m = true ∧ msource m = v ∧ mdest m = l ∧
          mterm m = currentTerm l ∧ mmatchIndex m ≥ k) → currentTerm v ≥ currentTerm l

invariant [HRInvAck_log]
  ∀ l : server, ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs l) →
      (pcRole l = Leader ∧ 1 ≤ k ∧ k ≤ TSeq.len (logs l) ∧ entryTerm (TSeq.nth (logs l) k) = currentTerm l) →
      ∀ v : server, (matchIndex l v ≥ k ∨ ∃ m : message, 0 < messages m ∧ mtype m = MsgKind.AppendEntriesResponse ∧
          msubtype m = SubKind.Replicate ∧ msuccess m = true ∧ msource m = v ∧ mdest m = l ∧
          mterm m = currentTerm l ∧ mmatchIndex m ≥ k) →
        (k ≤ TSeq.len (logs v) ∧ ∀ j : Int, 1 ≤ j → j ≤ k → TSeq.nth (logs v) j = TSeq.nth (logs l) j) ∨ ∃ e : electionRec, electionHistory e ∧ currentTerm l < eterm e ∧ eterm e ≤ currentTerm v ∧ ¬ (k ≤ TSeq.len (eentries e) ∧ ∀ j : Int, 1 ≤ j → j ≤ k → TSeq.nth (eentries e) j = TSeq.nth (logs l) j)

invariant [HRInvAck_vote]
  ∀ l : server, ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs l) →
      (pcRole l = Leader ∧ 1 ≤ k ∧ k ≤ TSeq.len (logs l) ∧ entryTerm (TSeq.nth (logs l) k) = currentTerm l) →
      ∀ c : server, (pcRole c = Candidate ∧ currentTerm c > currentTerm l) →
        ∀ v : server, (matchIndex l v ≥ k ∨ ∃ m : message, 0 < messages m ∧ mtype m = MsgKind.AppendEntriesResponse ∧
          msubtype m = SubKind.Replicate ∧ msuccess m = true ∧ msource m = v ∧ mdest m = l ∧
          mterm m = currentTerm l ∧ mmatchIndex m ≥ k) → (((∃ mv : message, 0 < messages mv ∧ (mtype mv = MsgKind.RequestVoteResponse ∧ mvoteGranted mv = true ∧
            msource mv = v ∧ mdest mv = c) ∧ mterm mv = currentTerm c) ∨
          (pcRole c ≠ Follower ∧ currentTerm c = currentTerm c ∧ FinSet.mem v (votesGranted c))) ∨
          (pendingVoteDef v ∧ pendingVoteCand v = c ∧ pendingVoteTerm v = currentTerm c)) →
          (k ≤ TSeq.len (logs c) ∧ ∀ j : Int, 1 ≤ j → j ≤ k → TSeq.nth (logs c) j = TSeq.nth (logs l) j) ∨ ∃ e : electionRec, electionHistory e ∧ currentTerm l < eterm e ∧ eterm e ≤ currentTerm c ∧ ¬ (k ≤ TSeq.len (eentries e) ∧ ∀ j : Int, 1 ≤ j → j ≤ k → TSeq.nth (eentries e) j = TSeq.nth (logs l) j)

invariant [HRInvAck_election]
  ∀ l : server, ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs l) →
      (pcRole l = Leader ∧ 1 ≤ k ∧ k ≤ TSeq.len (logs l) ∧ entryTerm (TSeq.nth (logs l) k) = currentTerm l) →
      ∀ e : electionRec, electionHistory e → (eterm e > currentTerm l ∧ ¬ (k ≤ TSeq.len (eentries e) ∧ ∀ j : Int, 1 ≤ j → j ≤ k → TSeq.nth (eentries e) j = TSeq.nth (logs l) j)) →
        (∃ e2 : electionRec, electionHistory e2 ∧ currentTerm l < eterm e2 ∧ eterm e2 < eterm e ∧ ¬ (k ≤ TSeq.len (eentries e2) ∧ ∀ j2 : Int, 1 ≤ j2 → j2 ≤ k → TSeq.nth (eentries e2) j2 = TSeq.nth (logs l) j2)) ∨
        (∃ Q : serverSet, (∀ x : server, FinSet.mem x Q → FinSet.mem x (configAt allServers (eentries e) (lastConfigIndex (eentries e)))) ∧ FinSet.card Q * 2 > FinSet.card (configAt allServers (eentries e) (lastConfigIndex (eentries e))) ∧
          ∀ v : server, FinSet.mem v Q → currentTerm v > currentTerm l ∧ ¬ (matchIndex l v ≥ k ∨ ∃ m : message, 0 < messages m ∧ mtype m = MsgKind.AppendEntriesResponse ∧
          msubtype m = SubKind.Replicate ∧ msuccess m = true ∧ msource m = v ∧ mdest m = l ∧
          mterm m = currentTerm l ∧ mmatchIndex m ≥ k))

-- HRInvCfgS, split: each clause below is one conjunct of the source clause.
invariant [HRInvCfgS_config]
  ∀ s : server, latestConfig s = configAt allServers (logs s) (lastConfigIndex (logs s))

invariant [HRInvCfgS_index]
  ∀ s : server, latestConfigIndex s = lastConfigIndex (logs s)

invariant [HRInvCfgE]
  ∀ n : Int, 0 ≤ n → ∀ x : logEntry, ((∃ Lx : logSeq, ((∃ sx : server, Lx = logs sx) ∨ (∃ ex : electionRec, electionHistory ex ∧ Lx = eentries ex) ∨
          (∃ cx : commitRec, commitHistory cx ∧ Lx = centries cx)) ∧ 1 ≤ n ∧ n ≤ TSeq.len Lx ∧ TSeq.nth Lx n = x) ∨
        (∃ mx : message, 0 < messages mx ∧ mtype mx = MsgKind.AppendEntriesRequest ∧ ∃ jx : Int, 1 ≤ jx ∧ jx ≤ TSeq.len (mentries mx) ∧
          n = mprevLogIndex mx + jx ∧ TSeq.nth (mentries mx) jx = x)) → entryKind x = EntryKind.ConfigEntry →
      ∃ a : commitRec, commitHistory a ∧ TSeq.len (centries a) > 0 ∧ entryTerm (TSeq.nth (centries a) (TSeq.len (centries a))) = cterm a ∧ entryTerm x = cterm a ∧ TSeq.len (centries a) < n ∧
        (∃ w : server, (¬ FinSet.mem w (configAt allServers (centries a) (lastConfigIndex (centries a))) ∧ entryConfig x = FinSet.insert w (configAt allServers (centries a) (lastConfigIndex (centries a)))) ∨
          (FinSet.mem w (configAt allServers (centries a) (lastConfigIndex (centries a))) ∧ entryConfig x = FinSet.remove w (configAt allServers (centries a) (lastConfigIndex (centries a))))) ∧
        ∀ r : Int, 0 ≤ r → ∀ z : logEntry,
          ((∃ Lz : logSeq, ((∃ sz : server, Lz = logs sz) ∨ (∃ ez : electionRec, electionHistory ez ∧ Lz = eentries ez) ∨
          (∃ cz : commitRec, commitHistory cz ∧ Lz = centries cz)) ∧ 1 ≤ r ∧ r ≤ TSeq.len Lz ∧ TSeq.nth Lz r = z) ∨
        (∃ mz : message, 0 < messages mz ∧ mtype mz = MsgKind.AppendEntriesRequest ∧ ∃ jz : Int, 1 ≤ jz ∧ jz ≤ TSeq.len (mentries mz) ∧
          r = mprevLogIndex mz + jz ∧ TSeq.nth (mentries mz) jz = z)) → (entryTerm z = entryTerm x ∧ TSeq.len (centries a) < r ∧ r < n) →
          entryKind z ≠ EntryKind.ConfigEntry

invariant [HRInvCfgL]
  ∀ s : server, (pcRole s = Leader ∧ committedConfigIndex s = latestConfigIndex s) →
      latestConfigIndex s ≤ commitIndex s ∨ entryTerm (TSeq.nth (logs s) (latestConfigIndex s)) < currentTerm s

-- HRCfgInv, split: each clause below is one conjunct of the source clause.
invariant [HRCfgInv_committed_le]
  ∀ i : server, committedConfigIndex i ≤ latestConfigIndex i

invariant [HRCfgInv_latest_le]
  ∀ i : server, latestConfigIndex i ≤ TSeq.len (logs i)

invariant [HRCfgInv_unique]
  ∀ i : server,
      ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (logs i) →
        (entryKind (TSeq.nth (logs i) k) = EntryKind.ConfigEntry ∧ k > maxI (commitIndex i) (committedConfigIndex i)) →
        k = latestConfigIndex i
