import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.«TLAPS-Bench».proofs.«etcd-raft-safety-chain».V1
import results.«TLAPS-Bench».proofs.«etcd-raft-safety-chain».V2
import VeilChain.Audit
import Mathlib.Util.TermReduce
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.MinMax
import Mathlib.Data.Set.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest

section
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
set_option veil.smt.trust false
set_option linter.unusedVariables false
open Classical Veil
set_option chain.leafSeconds 240
set_option chain.nativeSeconds 60

namespace Step_2

@[chain_leaf]
theorem «property».QuorumLogInv
    (server : Type)
    [inst : Inhabited server]
    (serverSet : Type)
    [inst_1 : Inhabited serverSet]
    (logSeq : Type)
    [inst_2 : Inhabited logSeq]
    (role : Type)
    [inst_3 : Inhabited role]
    (message : Type)
    [inst_4 : Inhabited message]
    (commitRec : Type)
    [inst_5 : Inhabited commitRec]
    (electionRec : Type)
    [inst_6 : Inhabited electionRec]
    (messageBag : Type)
    [inst_7 : Inhabited messageBag]
    (commitSet : Type)
    [inst_8 : Inhabited commitSet]
    (electionSet : Type)
    [inst_9 : Inhabited electionSet]
    [role_Enum : etcd_raft_v1.role_EnumClass role]
    [ss : TLA.FinSet server serverSet]
    [lq : TLA.TSeq etcd_raft_v0.Entry logSeq]
    [storedMessages : TLA.BagMembership message messageBag]
    [committed : TLA.FinSet commitRec commitSet]
    [elected : TLA.FinSet electionRec electionSet]
    (makeCommit : server → ℤ → logSeq → commitRec)
    (cserver : commitRec → server)
    (cterm : commitRec → ℤ)
    (centries : commitRec → logSeq)
    (makeElection : server → ℤ → logSeq → electionRec)
    (eserver : electionRec → server)
    (eterm : electionRec → ℤ)
    (eentries : electionRec → logSeq)
    (setIndex : serverSet → server → ℤ)
    (setAt : serverSet → ℤ → server)
    (termAt : logSeq → ℤ → ℤ)
    (lastTermOf : logSeq → ℤ)
    (initServer : serverSet)
    (commits_empty : ∀ (c : commitRec), ¬TLA.FinSet.mem (κ := commitSet) c TLA.FinSet.empty = Bool.true)
    (commits_insert : ∀ (h : commitSet) (c d : commitRec), TLA.FinSet.mem d (TLA.FinSet.insert c h) =
      Bool.true ↔ d = c ∨ TLA.FinSet.mem d h = Bool.true)
    (elections_empty : ∀ (e : electionRec), ¬TLA.FinSet.mem (κ := electionSet) e TLA.FinSet.empty = Bool.true)
    (elections_insert : ∀ (h : electionSet) (e f : electionRec), TLA.FinSet.mem f (TLA.FinSet.insert e h) =
      Bool.true ↔ f = e ∨ TLA.FinSet.mem f h = Bool.true)
    (commitRec_fields : ∀ (cserverArg : server) (ctermArg : ℤ) (centriesArg : logSeq), cserver (makeCommit
      cserverArg ctermArg centriesArg) = cserverArg ∧ cterm (makeCommit cserverArg ctermArg centriesArg) =
      ctermArg ∧ centries (makeCommit cserverArg ctermArg centriesArg) = centriesArg)
    (commitRec_extensional : ∀ (r : commitRec), makeCommit (cserver r) (cterm r) (centries r) = r)
    (electionRec_fields : ∀ (eserverArg : server) (etermArg : ℤ) (eentriesArg : logSeq), eserver (makeElection
      eserverArg etermArg eentriesArg) = eserverArg ∧ eterm (makeElection eserverArg etermArg eentriesArg) =
      etermArg ∧ eentries (makeElection eserverArg etermArg eentriesArg) = eentriesArg)
    (electionRec_extensional : ∀ (r : electionRec), makeElection (eserver r) (eterm r) (eentries r) = r)
    (set_extensional : ∀ (a b : serverSet), (∀ (x : server), TLA.FinSet.mem x a = TLA.FinSet.mem x b) → a = b)
    (set_empty : ∀ (x : server), ¬TLA.FinSet.mem (κ := serverSet) x TLA.FinSet.empty = Bool.true)
    (set_insert : ∀ (x y : server) (s : serverSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) = Bool.true ↔ x =
      y ∨ TLA.FinSet.mem x s = Bool.true)
    (set_remove : ∀ (x y : server) (s : serverSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) = Bool.true ↔ x ≠
      y ∧ TLA.FinSet.mem x s = Bool.true)
    (set_inter : ∀ (x : server) (a b : serverSet), TLA.FinSet.mem x (TLA.FinSet.inter a b) = Bool.true ↔
      TLA.FinSet.mem x a = Bool.true ∧ TLA.FinSet.mem x b = Bool.true)
    (set_card_nonneg : ∀ (s : serverSet), 0 ≤ TLA.FinSet.card s)
    (set_card_empty : TLA.FinSet.card (κ := serverSet) TLA.FinSet.empty = 0)
    (set_card_insert : ∀ (x : server) (s : serverSet), TLA.FinSet.card (TLA.FinSet.insert x s) = TLA.FinSet.card s + if TLA.FinSet.mem x s = Bool.true then 0 else 1)
    (set_card_remove : ∀ (x : server) (s : serverSet), TLA.FinSet.card (TLA.FinSet.remove x s) = TLA.FinSet.card s - if TLA.FinSet.mem x s = Bool.true then 1 else 0)
    (set_index_range : ∀ (s : serverSet) (x : server), TLA.FinSet.mem x s = Bool.true → 0 ≤ setIndex s x ∧
      setIndex s x < TLA.FinSet.card s)
    (set_index_inverse : ∀ (s : serverSet) (x : server), TLA.FinSet.mem x s = Bool.true → setAt s (setIndex s
      x) = x)
    (set_index_onto : ∀ (s : serverSet) (k : ℤ), 0 ≤ k → k < TLA.FinSet.card s → TLA.FinSet.mem (setAt s k) s
      = Bool.true ∧ setIndex s (setAt s k) = k)
    (seq_length_nonneg : ∀ (s : logSeq), 0 ≤ TLA.TSeq.len s)
    (seq_empty_length : TLA.TSeq.len (σ := logSeq) TLA.TSeq.empty = 0)
    (seq_extensional : ∀ (s t : logSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (k : ℤ), 1 ≤ k → k ≤
      TLA.TSeq.len s → TLA.TSeq.nth s k = TLA.TSeq.nth t k) → s = t)
    (seq_append_length : ∀ (s : logSeq) (e : etcd_raft_v0.Entry), TLA.TSeq.len (TLA.TSeq.append s e) =
      TLA.TSeq.len s + 1)
    (seq_append_before : ∀ (s : logSeq) (e : etcd_raft_v0.Entry) (k : ℤ), 1 ≤ k → k ≤ TLA.TSeq.len s →
      TLA.TSeq.nth (TLA.TSeq.append s e) k = TLA.TSeq.nth s k)
    (seq_append_last : ∀ (s : logSeq) (e : etcd_raft_v0.Entry), TLA.TSeq.nth (TLA.TSeq.append s e)
      (TLA.TSeq.len s + 1) = e)
    (seq_concat_length : ∀ (s t : logSeq), TLA.TSeq.len (TLA.TSeq.concat s t) = TLA.TSeq.len s + TLA.TSeq.len
      t)
    (seq_concat_left : ∀ (s t : logSeq) (k : ℤ), 1 ≤ k → k ≤ TLA.TSeq.len s → TLA.TSeq.nth (TLA.TSeq.concat s
      t) k = TLA.TSeq.nth s k)
    (seq_concat_right : ∀ (s t : logSeq) (k : ℤ), TLA.TSeq.len s < k → k ≤ TLA.TSeq.len s + TLA.TSeq.len t →
      TLA.TSeq.nth (TLA.TSeq.concat s t) k = TLA.TSeq.nth t (k - TLA.TSeq.len s))
    (subseq_length : ∀ (s : logSeq) (lo hi : ℤ), TLA.TSeq.len (TLA.TSeq.subSeq s lo hi) = if 0 ≤ hi - lo + 1 then hi - lo + 1 else 0)
    (subseq_entry : ∀ (s : logSeq) (lo hi k : ℤ), 1 ≤ k → k ≤ hi - lo + 1 → 1 ≤ lo + k - 1 → lo + k - 1 ≤
      TLA.TSeq.len s → TLA.TSeq.nth (TLA.TSeq.subSeq s lo hi) k = TLA.TSeq.nth s (lo + k - 1))
    (subseq_entry_total : ∀ (s : logSeq) (lo hi k : ℤ), 1 ≤ k → k ≤ hi - lo + 1 → TLA.TSeq.nth
      (TLA.TSeq.subSeq s lo hi) k = TLA.TSeq.nth s (lo + k - 1))
    (term_at_def : ∀ (l : logSeq) (i : ℤ), termAt l i = (TLA.TSeq.nth l i).1)
    (currentTerm : server → ℤ)
    (pcRole : server → role)
    (logs : server → logSeq)
    (commitIndex : server → ℤ)
    (configJoint1 : server → serverSet)
    (configJoint2 : server → serverSet)
    (configLearners : server → serverSet)
    (durTerm : server → ℤ)
    (durLogLen : server → ℤ)
    (durCommitIndex : server → ℤ)
    (durJoint1 : server → serverSet)
    (durJoint2 : server → serverSet)
    (durLearners : server → serverSet)
    (commits : commitSet)
    (elections : electionSet)
    (left : ∀ (i : server), 0 ≤ currentTerm i ∧ 0 ≤ commitIndex i ∧ 0 ≤ durTerm i ∧ 0 ≤ durLogLen i ∧ 0 ≤
      durCommitIndex i)
    (right_2 : ∀ (i : server) (k : ℤ), 1 ≤ k → k ≤ TLA.TSeq.len (logs i) → 0 ≤ (TLA.TSeq.nth (logs i) k).1)
    (left_3 : ∀ (i j : server) (k : ℤ), 1 ≤ k → k ≤ commitIndex i → k ≤ commitIndex j → TLA.TSeq.nth (logs i)
      k = TLA.TSeq.nth (logs j) k)
    (left_4 : ∀ (i j : server), currentTerm i = currentTerm j ∧ pcRole i = etcd_raft_v1.role_EnumClass.Leader
      ∧ pcRole j = etcd_raft_v1.role_EnumClass.Leader → i = j)
    (left_5 : ∀ (i j : server) (n : ℤ), pcRole i = etcd_raft_v1.role_EnumClass.Leader → 1 ≤ n → n ≤
      TLA.TSeq.len (logs j) → termAt (logs j) n = currentTerm i → n ≤ TLA.TSeq.len (logs i) ∧ termAt (logs i)
      n = currentTerm i)
    (left_6 : ∀ (i j : server) (n k : ℤ), 1 ≤ k → k ≤ n → n ≤ TLA.TSeq.len (logs i) → n ≤ TLA.TSeq.len (logs
      j) → termAt (logs i) n = termAt (logs j) n → TLA.TSeq.nth (logs i) k = TLA.TSeq.nth (logs j) k)
    (left_7 : ∀ (i : server) (S : serverSet), (∀ (s : server), TLA.FinSet.mem s S = Bool.true → TLA.FinSet.mem
      s initServer = Bool.true) → TLA.FinSet.card S * 2 > TLA.FinSet.card initServer → ∃ j, TLA.FinSet.mem j S
      = Bool.true ∧ commitIndex i ≤ TLA.TSeq.len (logs j) ∧ ∀ (k : ℤ), 1 ≤ k → k ≤ commitIndex i →
      TLA.TSeq.nth (logs j) k = TLA.TSeq.nth (logs i) k)
    (left_8 : ∀ (i : server) (Q : serverSet), (∀ (s : server), TLA.FinSet.mem s Q = Bool.true → TLA.FinSet.mem
      s initServer = Bool.true) → TLA.FinSet.card Q * 2 > TLA.FinSet.card initServer → (∀ (j : server),
      TLA.FinSet.mem j Q = Bool.true → lastTermOf (logs i) > lastTermOf (logs j) ∨ lastTermOf (logs i) =
      lastTermOf (logs j) ∧ TLA.TSeq.len (logs i) ≥ TLA.TSeq.len (logs j)) → ∀ (j : server), commitIndex j ≤
      TLA.TSeq.len (logs i) ∧ ∀ (k : ℤ), 1 ≤ k → k ≤ commitIndex j → TLA.TSeq.nth (logs i) k = TLA.TSeq.nth
      (logs j) k)
    (left_9 : ∀ (c : commitRec), TLA.FinSet.mem c commits = Bool.true → ∀ (e : electionRec), TLA.FinSet.mem e
      elections = Bool.true → cterm c < eterm e → TLA.TSeq.len (centries c) ≤ TLA.TSeq.len (eentries e) ∧ ∀ (k
      : ℤ), 1 ≤ k → k ≤ TLA.TSeq.len (centries c) → TLA.TSeq.nth (centries c) k = TLA.TSeq.nth (eentries e) k)
    (left_10 : ∀ (i : server), pcRole i = etcd_raft_v1.role_EnumClass.Leader → commitIndex i ≤ durLogLen i)
    (left_13 : ∀ (i : server), configJoint1 i = initServer ∧ configJoint2 i = TLA.FinSet.empty ∧
      configLearners i = TLA.FinSet.empty ∧ durJoint1 i = initServer ∧ durJoint2 i = TLA.FinSet.empty ∧
      durLearners i = TLA.FinSet.empty)
    (last_term_def : ∀ (l : logSeq), lastTermOf l = if TLA.TSeq.len l = 0 then 0 else termAt l (TLA.TSeq.len l)) :
    ∀ (i : server) (S : serverSet), (∀ (s : server), TLA.FinSet.mem s S = Bool.true → TLA.FinSet.mem s
      (configJoint1 i) = Bool.true) → TLA.FinSet.card S * 2 > TLA.FinSet.card (configJoint1 i) → ∃ j,
      TLA.FinSet.mem j S = Bool.true ∧ TLA.TSeq.len (TLA.TSeq.subSeq (logs i) 1 (commitIndex i)) ≤
      TLA.TSeq.len (logs j) ∧ ∀ (k : ℤ), 1 ≤ k → k ≤ TLA.TSeq.len (TLA.TSeq.subSeq (logs i) 1 (commitIndex i))
      → TLA.TSeq.nth (TLA.TSeq.subSeq (logs i) 1 (commitIndex i)) k = TLA.TSeq.nth (logs j) k := by
  intro i S hS hc
  have h13 := (left_13 i).1
  rw [h13] at hS hc
  obtain ⟨j, hj, hlen, hk⟩ := left_7 i S hS hc
  have hci := (left i).2.1
  have hl : TLA.TSeq.len (TLA.TSeq.subSeq (logs i) 1 (commitIndex i)) = commitIndex i := by
    rw [subseq_length]; split_ifs <;> omega
  refine ⟨j, hj, ?_, ?_⟩
  · rw [hl]; exact hlen
  · intro k hk1 hk2
    rw [hl] at hk2
    rw [subseq_entry_total _ 1 (commitIndex i) k hk1 (by omega)]
    have := hk k hk1 hk2
    rw [this]; congr 1; omega

@[chain_leaf]
theorem «property».LogMatchingInv
    (server : Type)
    [inst : Inhabited server]
    (serverSet : Type)
    [inst_1 : Inhabited serverSet]
    (logSeq : Type)
    [inst_2 : Inhabited logSeq]
    (role : Type)
    [inst_3 : Inhabited role]
    (message : Type)
    [inst_4 : Inhabited message]
    (commitRec : Type)
    [inst_5 : Inhabited commitRec]
    (electionRec : Type)
    [inst_6 : Inhabited electionRec]
    (messageBag : Type)
    [inst_7 : Inhabited messageBag]
    (commitSet : Type)
    [inst_8 : Inhabited commitSet]
    (electionSet : Type)
    [inst_9 : Inhabited electionSet]
    [role_Enum : etcd_raft_v1.role_EnumClass role]
    [ss : TLA.FinSet server serverSet]
    [lq : TLA.TSeq etcd_raft_v0.Entry logSeq]
    [storedMessages : TLA.BagMembership message messageBag]
    [committed : TLA.FinSet commitRec commitSet]
    [elected : TLA.FinSet electionRec electionSet]
    (makeCommit : server → ℤ → logSeq → commitRec)
    (cserver : commitRec → server)
    (cterm : commitRec → ℤ)
    (centries : commitRec → logSeq)
    (makeElection : server → ℤ → logSeq → electionRec)
    (eserver : electionRec → server)
    (eterm : electionRec → ℤ)
    (eentries : electionRec → logSeq)
    (termAt : logSeq → ℤ → ℤ)
    (lastTermOf : logSeq → ℤ)
    (initServer : serverSet)
    (commitRec_fields : ∀ (cserverArg : server) (ctermArg : ℤ) (centriesArg : logSeq), cserver (makeCommit
      cserverArg ctermArg centriesArg) = cserverArg ∧ cterm (makeCommit cserverArg ctermArg centriesArg) =
      ctermArg ∧ centries (makeCommit cserverArg ctermArg centriesArg) = centriesArg)
    (commitRec_extensional : ∀ (r : commitRec), makeCommit (cserver r) (cterm r) (centries r) = r)
    (electionRec_fields : ∀ (eserverArg : server) (etermArg : ℤ) (eentriesArg : logSeq), eserver (makeElection
      eserverArg etermArg eentriesArg) = eserverArg ∧ eterm (makeElection eserverArg etermArg eentriesArg) =
      etermArg ∧ eentries (makeElection eserverArg etermArg eentriesArg) = eentriesArg)
    (electionRec_extensional : ∀ (r : electionRec), makeElection (eserver r) (eterm r) (eentries r) = r)
    (seq_length_nonneg : ∀ (s : logSeq), 0 ≤ TLA.TSeq.len s)
    (seq_empty_length : TLA.TSeq.len (σ := logSeq) TLA.TSeq.empty = 0)
    (seq_extensional : ∀ (s t : logSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (k : ℤ), 1 ≤ k → k ≤
      TLA.TSeq.len s → TLA.TSeq.nth s k = TLA.TSeq.nth t k) → s = t)
    (seq_append_length : ∀ (s : logSeq) (e : etcd_raft_v0.Entry), TLA.TSeq.len (TLA.TSeq.append s e) =
      TLA.TSeq.len s + 1)
    (seq_append_before : ∀ (s : logSeq) (e : etcd_raft_v0.Entry) (k : ℤ), 1 ≤ k → k ≤ TLA.TSeq.len s →
      TLA.TSeq.nth (TLA.TSeq.append s e) k = TLA.TSeq.nth s k)
    (seq_append_last : ∀ (s : logSeq) (e : etcd_raft_v0.Entry), TLA.TSeq.nth (TLA.TSeq.append s e)
      (TLA.TSeq.len s + 1) = e)
    (seq_concat_length : ∀ (s t : logSeq), TLA.TSeq.len (TLA.TSeq.concat s t) = TLA.TSeq.len s + TLA.TSeq.len
      t)
    (seq_concat_left : ∀ (s t : logSeq) (k : ℤ), 1 ≤ k → k ≤ TLA.TSeq.len s → TLA.TSeq.nth (TLA.TSeq.concat s
      t) k = TLA.TSeq.nth s k)
    (seq_concat_right : ∀ (s t : logSeq) (k : ℤ), TLA.TSeq.len s < k → k ≤ TLA.TSeq.len s + TLA.TSeq.len t →
      TLA.TSeq.nth (TLA.TSeq.concat s t) k = TLA.TSeq.nth t (k - TLA.TSeq.len s))
    (subseq_length : ∀ (s : logSeq) (lo hi : ℤ), TLA.TSeq.len (TLA.TSeq.subSeq s lo hi) = if 0 ≤ hi - lo + 1 then hi - lo + 1 else 0)
    (subseq_entry : ∀ (s : logSeq) (lo hi k : ℤ), 1 ≤ k → k ≤ hi - lo + 1 → 1 ≤ lo + k - 1 → lo + k - 1 ≤
      TLA.TSeq.len s → TLA.TSeq.nth (TLA.TSeq.subSeq s lo hi) k = TLA.TSeq.nth s (lo + k - 1))
    (subseq_entry_total : ∀ (s : logSeq) (lo hi k : ℤ), 1 ≤ k → k ≤ hi - lo + 1 → TLA.TSeq.nth
      (TLA.TSeq.subSeq s lo hi) k = TLA.TSeq.nth s (lo + k - 1))
    (term_at_def : ∀ (l : logSeq) (i : ℤ), termAt l i = (TLA.TSeq.nth l i).1)
    (currentTerm : server → ℤ)
    (pcRole : server → role)
    (logs : server → logSeq)
    (commitIndex : server → ℤ)
    (configJoint1 : server → serverSet)
    (configJoint2 : server → serverSet)
    (configLearners : server → serverSet)
    (durTerm : server → ℤ)
    (durLogLen : server → ℤ)
    (durCommitIndex : server → ℤ)
    (durJoint1 : server → serverSet)
    (durJoint2 : server → serverSet)
    (durLearners : server → serverSet)
    (commits : commitSet)
    (elections : electionSet)
    (left : ∀ (i : server), 0 ≤ currentTerm i ∧ 0 ≤ commitIndex i ∧ 0 ≤ durTerm i ∧ 0 ≤ durLogLen i ∧ 0 ≤
      durCommitIndex i)
    (right_2 : ∀ (i : server) (k : ℤ), 1 ≤ k → k ≤ TLA.TSeq.len (logs i) → 0 ≤ (TLA.TSeq.nth (logs i) k).1)
    (left_3 : ∀ (i j : server) (k : ℤ), 1 ≤ k → k ≤ commitIndex i → k ≤ commitIndex j → TLA.TSeq.nth (logs i)
      k = TLA.TSeq.nth (logs j) k)
    (left_4 : ∀ (i j : server), currentTerm i = currentTerm j ∧ pcRole i = etcd_raft_v1.role_EnumClass.Leader
      ∧ pcRole j = etcd_raft_v1.role_EnumClass.Leader → i = j)
    (left_5 : ∀ (i j : server) (n : ℤ), pcRole i = etcd_raft_v1.role_EnumClass.Leader → 1 ≤ n → n ≤
      TLA.TSeq.len (logs j) → termAt (logs j) n = currentTerm i → n ≤ TLA.TSeq.len (logs i) ∧ termAt (logs i)
      n = currentTerm i)
    (left_6 : ∀ (i j : server) (n k : ℤ), 1 ≤ k → k ≤ n → n ≤ TLA.TSeq.len (logs i) → n ≤ TLA.TSeq.len (logs
      j) → termAt (logs i) n = termAt (logs j) n → TLA.TSeq.nth (logs i) k = TLA.TSeq.nth (logs j) k)
    (left_7 : ∀ (i : server) (S : serverSet), (∀ (s : server), TLA.FinSet.mem s S = Bool.true → TLA.FinSet.mem
      s initServer = Bool.true) → TLA.FinSet.card S * 2 > TLA.FinSet.card initServer → ∃ j, TLA.FinSet.mem j S
      = Bool.true ∧ commitIndex i ≤ TLA.TSeq.len (logs j) ∧ ∀ (k : ℤ), 1 ≤ k → k ≤ commitIndex i →
      TLA.TSeq.nth (logs j) k = TLA.TSeq.nth (logs i) k)
    (left_8 : ∀ (i : server) (Q : serverSet), (∀ (s : server), TLA.FinSet.mem s Q = Bool.true → TLA.FinSet.mem
      s initServer = Bool.true) → TLA.FinSet.card Q * 2 > TLA.FinSet.card initServer → (∀ (j : server),
      TLA.FinSet.mem j Q = Bool.true → lastTermOf (logs i) > lastTermOf (logs j) ∨ lastTermOf (logs i) =
      lastTermOf (logs j) ∧ TLA.TSeq.len (logs i) ≥ TLA.TSeq.len (logs j)) → ∀ (j : server), commitIndex j ≤
      TLA.TSeq.len (logs i) ∧ ∀ (k : ℤ), 1 ≤ k → k ≤ commitIndex j → TLA.TSeq.nth (logs i) k = TLA.TSeq.nth
      (logs j) k)
    (left_9 : ∀ (c : commitRec), TLA.FinSet.mem c commits = Bool.true → ∀ (e : electionRec), TLA.FinSet.mem e
      elections = Bool.true → cterm c < eterm e → TLA.TSeq.len (centries c) ≤ TLA.TSeq.len (eentries e) ∧ ∀ (k
      : ℤ), 1 ≤ k → k ≤ TLA.TSeq.len (centries c) → TLA.TSeq.nth (centries c) k = TLA.TSeq.nth (eentries e) k)
    (left_10 : ∀ (i : server), pcRole i = etcd_raft_v1.role_EnumClass.Leader → commitIndex i ≤ durLogLen i)
    (left_13 : ∀ (i : server), configJoint1 i = initServer ∧ configJoint2 i = TLA.FinSet.empty ∧
      configLearners i = TLA.FinSet.empty ∧ durJoint1 i = initServer ∧ durJoint2 i = TLA.FinSet.empty ∧
      durLearners i = TLA.FinSet.empty)
    (last_term_def : ∀ (l : logSeq), lastTermOf l = if TLA.TSeq.len l = 0 then 0 else termAt l (TLA.TSeq.len l)) :
    ∀ (i j : server) (n : ℤ), 1 ≤ n → n ≤ TLA.TSeq.len (logs i) → n ≤ TLA.TSeq.len (logs j) → termAt (logs i)
      n = termAt (logs j) n → TLA.TSeq.subSeq (logs i) 1 n = TLA.TSeq.subSeq (logs j) 1 n := by
  intro i j n h1 h2 h3 h4
  have hl : ∀ (s : logSeq), TLA.TSeq.len (TLA.TSeq.subSeq s 1 n) = n := by
    intro s
    rw [subseq_length]; split_ifs <;> omega
  apply seq_extensional
  · rw [hl (logs i), hl (logs j)]
  · intro k hk1 hk2
    rw [hl (logs i)] at hk2
    rw [subseq_entry_total _ 1 n k hk1 (by omega), subseq_entry_total _ 1 n k hk1 (by omega)]
    have := left_6 i j n k hk1 hk2 h2 h3 h4
    have e : (1 + k - 1) = k := by omega
    rw [e]; exact this
end Step_2
open Step_2

set_option chain.relativeProofNames true in
#chain_step Simplify : etcd_raft_v1 => etcd_raft_v2
  preserve [LogInv, MoreThanOneLeaderInv, ElectionSafetyInv, LogMatchingInv, QuorumLogInv, MoreUpToDateCorrectInv, LeaderCompletenessInv, CommittedIsDurableInv, NumericDomains] from [LogInv, MoreThanOneLeaderInv, ElectionSafetyInv, LogMatchingInv, QuorumLogInv, MoreUpToDateCorrectInv, LeaderCompletenessInv, CommittedIsDurableInv, NumericDomains]
  kind modify_action
  state_map s => {
      networkMessages := s.networkMessages,
      networkPending := s.networkPending,
      sentMsg := s.sentMsg,
      pendMsg := s.pendMsg,
      currentTerm := s.currentTerm,
      pcRole := s.pcRole,
      votedFor := s.votedFor,
      votedForDef := s.votedForDef,
      logs := s.logs,
      commitIndex := s.commitIndex,
      votesResponded := s.votesResponded,
      votesGranted := s.votesGranted,
      matchIndex := s.matchIndex,
      pendingConfChangeIndex := s.pendingConfChangeIndex,
      configJoint1 := s.configJoint1,
      configJoint2 := s.configJoint2,
      configLearners := s.configLearners,
      reconfigCount := s.reconfigCount,
      durTerm := s.durTerm,
      durVotedFor := s.durVotedFor,
      durVotedForDef := s.durVotedForDef,
      durLogLen := s.durLogLen,
      durLogEntries := s.durLogEntries,
      durCommitIndex := s.durCommitIndex,
      durJoint1 := s.durJoint1,
      durJoint2 := s.durJoint2,
      durLearners := s.durLearners,
      commits := s.commits,
      elections := s.elections }
  theory_map th => {
      makeMessage := th.makeMessage,
      mtype := th.mtype,
      msubtype := th.msubtype,
      mterm := th.mterm,
      mlastLogTerm := th.mlastLogTerm,
      mlastLogIndex := th.mlastLogIndex,
      mvoteGranted := th.mvoteGranted,
      mprevLogIndex := th.mprevLogIndex,
      mprevLogTerm := th.mprevLogTerm,
      mentries := th.mentries,
      mcommitIndex := th.mcommitIndex,
      msuccess := th.msuccess,
      mmatchIndex := th.mmatchIndex,
      msource := th.msource,
      mdest := th.mdest,
      makeCommit := th.makeCommit,
      cserver := th.cserver,
      cterm := th.cterm,
      centries := th.centries,
      makeElection := th.makeElection,
      eserver := th.eserver,
      eterm := th.eterm,
      eentries := th.eentries,
      setIndex := th.setIndex,
      setAt := th.setAt,
      termAt := th.termAt,
      lastTermOf := th.lastTermOf,
      initServer := th.initServer,
      nilServer := th.nilServer,
      emptyBag := th.emptyBag,
      insertMessage := th.insertMessage,
      removeMessage := th.removeMessage,
      multiplicity := th.multiplicity,
      deliverFrom := th.deliverFrom,
      discardFrom := th.discardFrom }
  coupled_by [pend_coupling, net_coupling, config_const, const_zero]
  action_map
    Timeout i => Timeout i
    RequestVote i j => RequestVote i j
    AppendEntries i j => AppendEntries i j
    Heartbeat i j => Heartbeat i j
    SendSnapshot i j => SendSnapshot i j
    AppendEntriesToSelf i => AppendEntriesToSelf i
    BecomeLeader i => BecomeLeader i
    ClientRequest i => ClientRequest i
    AdvanceCommitIndex i => AdvanceCommitIndex i
    Ready i => Ready i
    StepDownToFollower i => StepDownToFollower i
    Restart i => Restart i
    Receive_UpdateTerm => Receive_UpdateTerm
    Receive_HandleRequestVoteRequest => Receive_HandleRequestVoteRequest
    Receive_HandleRequestVoteResponse => Receive_HandleRequestVoteResponse
    Receive_DropStaleResponse => Receive_DropStaleResponse
    Receive_HandleAppendEntriesResponse => Receive_HandleAppendEntriesResponse
    Receive_RejectAppendEntriesRequest => Receive_RejectAppendEntriesRequest
    Receive_ReturnToFollowerState => Receive_ReturnToFollowerState
    Receive_AppendEntriesAlreadyDone => Receive_AppendEntriesAlreadyDone
    Receive_ConflictAppendEntriesRequest => Receive_ConflictAppendEntriesRequest
    Receive_NoConflictAppendEntriesRequest => Receive_NoConflictAppendEntriesRequest
    DuplicateMessage => DuplicateMessage
    DropMessage => DropMessage

end
