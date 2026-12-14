import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.«TLAPS-Bench».proofs.«etcd-raft-safety-chain».V3
import results.«TLAPS-Bench».proofs.«etcd-raft-safety-chain».V5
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

namespace Step_5

theorem qp_disjoint_card_le {server serverSet : Type} [TLA.FinSet server serverSet]
    (hext : ∀ (a b : serverSet), (∀ (x : server), TLA.FinSet.mem x a = TLA.FinSet.mem x b) → a = b)
    (hempty : ∀ (x : server), ¬TLA.FinSet.mem x (TLA.FinSet.empty : serverSet) = true)
    (hrem : ∀ (x y : server) (s : serverSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) = true ↔ x ≠ y ∧ TLA.FinSet.mem x s = true)
    (hnn : ∀ s : serverSet, 0 ≤ TLA.FinSet.card s)
    (hce : TLA.FinSet.card (TLA.FinSet.empty : serverSet) = 0)
    (hcr : ∀ (x : server) (s : serverSet), TLA.FinSet.card (TLA.FinSet.remove x s) = TLA.FinSet.card s - if TLA.FinSet.mem x s = true then 1 else 0) :
    ∀ n : Nat, ∀ I A B : serverSet, TLA.FinSet.card I ≤ (n : Int) →
      (∀ s, TLA.FinSet.mem s A = true → TLA.FinSet.mem s I = true) →
      (∀ s, TLA.FinSet.mem s B = true → TLA.FinSet.mem s I = true) →
      (∀ s, ¬(TLA.FinSet.mem s A = true ∧ TLA.FinSet.mem s B = true)) →
      TLA.FinSet.card A + TLA.FinSet.card B ≤ TLA.FinSet.card I := by
  intro n
  induction n with
  | zero =>
    intro I A B hI hA hB hd
    by_cases hx : ∃ x, TLA.FinSet.mem x I = true
    · obtain ⟨x, hx⟩ := hx
      have h1 := hcr x I
      have h2 := hnn (TLA.FinSet.remove x I)
      rw [if_pos hx] at h1
      omega
    · push_neg at hx
      have hIe : I = TLA.FinSet.empty := hext _ _ (fun x => by
        have := hx x; have := hempty x; simp_all)
      have hAe : A = TLA.FinSet.empty := hext _ _ (fun x => by
        have := hx x; have := hempty x; have := hA x
        cases h : TLA.FinSet.mem x A <;> simp_all)
      have hBe : B = TLA.FinSet.empty := hext _ _ (fun x => by
        have := hx x; have := hempty x; have := hB x
        cases h : TLA.FinSet.mem x B <;> simp_all)
      subst hIe hAe hBe
      omega
  | succ n ih =>
    intro I A B hI hA hB hd
    by_cases hx : ∃ x, TLA.FinSet.mem x I = true
    · obtain ⟨x, hx⟩ := hx
      have h1 := hcr x I
      have h2 := hcr x A
      have h3 := hcr x B
      rw [if_pos hx] at h1
      have key := ih (TLA.FinSet.remove x I) (TLA.FinSet.remove x A) (TLA.FinSet.remove x B)
        (by omega)
        (fun s hs => by
          rw [hrem] at hs ⊢
          exact ⟨hs.1, hA s hs.2⟩)
        (fun s hs => by
          rw [hrem] at hs ⊢
          exact ⟨hs.1, hB s hs.2⟩)
        (fun s ⟨h1, h2⟩ => by
          rw [hrem] at h1 h2
          exact hd s ⟨h1.2, h2.2⟩)
      have hdx := hd x
      by_cases ha : TLA.FinSet.mem x A = true
      · by_cases hb : TLA.FinSet.mem x B = true
        · exact absurd ⟨ha, hb⟩ hdx
        · rw [if_pos ha] at h2; rw [if_neg hb] at h3; omega
      · by_cases hb : TLA.FinSet.mem x B = true
        · rw [if_neg ha] at h2; rw [if_pos hb] at h3; omega
        · rw [if_neg ha] at h2; rw [if_neg hb] at h3; omega
    · clear ih
      push_neg at hx
      have hIe : I = TLA.FinSet.empty := hext _ _ (fun x => by
        have := hx x; have := hempty x; simp_all)
      have hAe : A = TLA.FinSet.empty := hext _ _ (fun x => by
        have := hx x; have := hempty x; have := hA x
        cases h : TLA.FinSet.mem x A <;> simp_all)
      have hBe : B = TLA.FinSet.empty := hext _ _ (fun x => by
        have := hx x; have := hempty x; have := hB x
        cases h : TLA.FinSet.mem x B <;> simp_all)
      subst hIe hAe hBe
      omega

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
    (commitSet : Type)
    [inst_7 : Inhabited commitSet]
    (electionSet : Type)
    [inst_8 : Inhabited electionSet]
    [role_Enum : etcd_raft_v3.role_EnumClass role]
    [ss : TLA.FinSet server serverSet]
    [lq : TLA.TSeq etcd_raft_v0.Entry logSeq]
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
    (subseq_length : ∀ (s : logSeq) (lo hi : ℤ), 0 ≤ hi - lo + 1 → TLA.TSeq.len (TLA.TSeq.subSeq s lo hi) = hi
      - lo + 1)
    (subseq_length_empty : ∀ (s : logSeq) (lo hi : ℤ), hi - lo + 1 < 0 → TLA.TSeq.len (TLA.TSeq.subSeq s lo
      hi) = 0)
    (subseq_entry : ∀ (s : logSeq) (lo hi k : ℤ), 1 ≤ k → k ≤ hi - lo + 1 → 1 ≤ lo + k - 1 → lo + k - 1 ≤
      TLA.TSeq.len s → TLA.TSeq.nth (TLA.TSeq.subSeq s lo hi) k = TLA.TSeq.nth s (lo + k - 1))
    (subseq_entry_total : ∀ (s : logSeq) (lo hi k : ℤ), 1 ≤ k → k ≤ hi - lo + 1 → TLA.TSeq.nth
      (TLA.TSeq.subSeq s lo hi) k = TLA.TSeq.nth s (lo + k - 1))
    (term_at_def : ∀ (l : logSeq) (i : ℤ), termAt l i = (TLA.TSeq.nth l i).1)
    (currentTerm : server → ℤ)
    (pcRole : server → role)
    (logs : server → logSeq)
    (commitIndex : server → ℤ)
    (durTerm : server → ℤ)
    (durLogLen : server → ℤ)
    (durCommitIndex : server → ℤ)
    (commits : commitSet)
    (elections : electionSet)
    (left : ∀ (i : server), 0 ≤ currentTerm i ∧ 0 ≤ commitIndex i ∧ 0 ≤ durTerm i ∧ 0 ≤ durLogLen i ∧ 0 ≤
      durCommitIndex i)
    (right_2 : ∀ (i : server) (k : ℤ), 1 ≤ k → k ≤ TLA.TSeq.len (logs i) → 0 ≤ (TLA.TSeq.nth (logs i) k).1)
    (left_2 : ∀ (i j : server) (k : ℤ), 1 ≤ k → k ≤ commitIndex i → k ≤ commitIndex j → TLA.TSeq.nth (logs i)
      k = TLA.TSeq.nth (logs j) k)
    (left_3 : ∀ (i j : server), currentTerm i = currentTerm j ∧ pcRole i = etcd_raft_v3.role_EnumClass.Leader
      ∧ pcRole j = etcd_raft_v3.role_EnumClass.Leader → i = j)
    (left_4 : ∀ (i j : server) (n : ℤ), pcRole i = etcd_raft_v3.role_EnumClass.Leader → 1 ≤ n → n ≤
      TLA.TSeq.len (logs j) → termAt (logs j) n = currentTerm i → n ≤ TLA.TSeq.len (logs i) ∧ termAt (logs i)
      n = currentTerm i)
    (left_5 : ∀ (i j : server) (n k : ℤ), 1 ≤ k → k ≤ n → n ≤ TLA.TSeq.len (logs i) → n ≤ TLA.TSeq.len (logs
      j) → termAt (logs i) n = termAt (logs j) n → TLA.TSeq.nth (logs i) k = TLA.TSeq.nth (logs j) k)
    (left_8 : ∀ (c : commitRec), TLA.FinSet.mem c commits = Bool.true → ∀ (e : electionRec), TLA.FinSet.mem e
      elections = Bool.true → cterm c < eterm e → TLA.TSeq.len (centries c) ≤ TLA.TSeq.len (eentries e) ∧ ∀ (k
      : ℤ), 1 ≤ k → k ≤ TLA.TSeq.len (centries c) → TLA.TSeq.nth (centries c) k = TLA.TSeq.nth (eentries e) k)
    (left_9 : ∀ (i : server), pcRole i = etcd_raft_v3.role_EnumClass.Leader → commitIndex i ≤ durLogLen i)
    (last_term_def : ∀ (l : logSeq), lastTermOf l = if TLA.TSeq.len l = 0 then 0 else termAt l (TLA.TSeq.len l))
    (left_6 : ∀ (i : server) (S : serverSet), (∀ (s : server), TLA.FinSet.mem s S = Bool.true → TLA.FinSet.mem
      s initServer = Bool.true) ∧ TLA.FinSet.card S * 2 > TLA.FinSet.card initServer → ∃ j, TLA.FinSet.mem j S
      = Bool.true ∧ commitIndex i ≤ TLA.TSeq.len (logs j) ∧ ∀ (k : ℤ), 1 ≤ k → k ≤ commitIndex i →
      TLA.TSeq.nth (logs j) k = TLA.TSeq.nth (logs i) k)
    (left_7 : ∀ (i : server) (Q : serverSet), (∀ (s : server), TLA.FinSet.mem s Q = Bool.true → TLA.FinSet.mem
      s initServer = Bool.true) ∧ TLA.FinSet.card Q * 2 > TLA.FinSet.card initServer → (∀ (j : server),
      TLA.FinSet.mem j Q = Bool.true → lastTermOf (logs i) > lastTermOf (logs j) ∨ lastTermOf (logs i) =
      lastTermOf (logs j) ∧ TLA.TSeq.len (logs i) ≥ TLA.TSeq.len (logs j)) → ∀ (j : server), commitIndex j ≤
      TLA.TSeq.len (logs i) ∧ ∀ (k : ℤ), 1 ≤ k → k ≤ commitIndex j → TLA.TSeq.nth (logs i) k = TLA.TSeq.nth
      (logs j) k) :
    ∀ (i : server) (S : serverSet), (∀ (s : server), TLA.FinSet.mem s S = Bool.true → TLA.FinSet.mem s
      initServer = Bool.true) → TLA.FinSet.card S * 2 > TLA.FinSet.card initServer → ∃ j, TLA.FinSet.mem j S =
      Bool.true ∧ commitIndex i ≤ TLA.TSeq.len (logs j) ∧ ∀ (k : ℤ), 1 ≤ k → k ≤ commitIndex i → TLA.TSeq.nth
      (logs j) k = TLA.TSeq.nth (logs i) k := by
  intro i S h1 h2
  exact left_6 i S ⟨h1, h2⟩

@[chain_leaf]
theorem «assumptions».quorum_intersect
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
    (commitSet : Type)
    [inst_7 : Inhabited commitSet]
    (electionSet : Type)
    [inst_8 : Inhabited electionSet]
    [role_Enum : etcd_raft_v3.role_EnumClass role]
    [ss : TLA.FinSet server serverSet]
    [lq : TLA.TSeq etcd_raft_v0.Entry logSeq]
    [committed : TLA.FinSet commitRec commitSet]
    [elected : TLA.FinSet electionRec electionSet]
    (setIndex : serverSet → server → ℤ)
    (setAt : serverSet → ℤ → server)
    (initServer : serverSet)
    (hguard0 : ∀ (c : commitRec), ¬TLA.FinSet.mem (κ := commitSet) c TLA.FinSet.empty = Bool.true)
    (hguard1 : ∀ (h : commitSet) (c d : commitRec), TLA.FinSet.mem d (TLA.FinSet.insert c h) = Bool.true ↔ d =
      c ∨ TLA.FinSet.mem d h = Bool.true)
    (hguard2 : ∀ (e : electionRec), ¬TLA.FinSet.mem (κ := electionSet) e TLA.FinSet.empty = Bool.true)
    (hguard3 : ∀ (h : electionSet) (e f : electionRec), TLA.FinSet.mem f (TLA.FinSet.insert e h) = Bool.true ↔
      f = e ∨ TLA.FinSet.mem f h = Bool.true)
    (hguard10 : ∀ (a b : serverSet), (∀ (x : server), TLA.FinSet.mem x a = TLA.FinSet.mem x b) → a = b)
    (hguard11 : ∀ (x : server), ¬TLA.FinSet.mem (κ := serverSet) x TLA.FinSet.empty = Bool.true)
    (hguard12 : ∀ (x y : server) (s : serverSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) = Bool.true ↔ x = y
      ∨ TLA.FinSet.mem x s = Bool.true)
    (hguard13 : ∀ (x y : server) (s : serverSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) = Bool.true ↔ x ≠ y
      ∧ TLA.FinSet.mem x s = Bool.true)
    (hguard14 : ∀ (x : server) (a b : serverSet), TLA.FinSet.mem x (TLA.FinSet.inter a b) = Bool.true ↔
      TLA.FinSet.mem x a = Bool.true ∧ TLA.FinSet.mem x b = Bool.true)
    (hguard15 : ∀ (s : serverSet), 0 ≤ TLA.FinSet.card s)
    (hguard16 : TLA.FinSet.card (κ := serverSet) TLA.FinSet.empty = 0)
    (hguard17 : ∀ (x : server) (s : serverSet), TLA.FinSet.card (TLA.FinSet.insert x s) = TLA.FinSet.card s + if TLA.FinSet.mem x s = Bool.true then 0 else 1)
    (hguard18 : ∀ (x : server) (s : serverSet), TLA.FinSet.card (TLA.FinSet.remove x s) = TLA.FinSet.card s - if TLA.FinSet.mem x s = Bool.true then 1 else 0)
    (hguard19 : ∀ (s : serverSet) (x : server), TLA.FinSet.mem x s = Bool.true → 0 ≤ setIndex s x ∧ setIndex s
      x < TLA.FinSet.card s)
    (hguard20 : ∀ (s : serverSet) (x : server), TLA.FinSet.mem x s = Bool.true → setAt s (setIndex s x) = x)
    (hguard21 : ∀ (s : serverSet) (k : ℤ), 0 ≤ k → k < TLA.FinSet.card s → TLA.FinSet.mem (setAt s k) s =
      Bool.true ∧ setIndex s (setAt s k) = k) :
    ∀ (A B : serverSet), (∀ (s : server), TLA.FinSet.mem s A = Bool.true → TLA.FinSet.mem s initServer =
      Bool.true) ∧ TLA.FinSet.card A * 2 > TLA.FinSet.card initServer → (∀ (s : server), TLA.FinSet.mem s B =
      Bool.true → TLA.FinSet.mem s initServer = Bool.true) ∧ TLA.FinSet.card B * 2 > TLA.FinSet.card
      initServer → ∃ s, TLA.FinSet.mem s A = Bool.true ∧ TLA.FinSet.mem s B = Bool.true := by
  intro A B ⟨hA, hcA⟩ ⟨hB, hcB⟩
  by_contra hne
  push_neg at hne
  have key := qp_disjoint_card_le hguard10 hguard11 hguard13 hguard15 hguard16 hguard18 (TLA.FinSet.card initServer).toNat initServer A B (by omega) hA hB (fun s ⟨h1, h2⟩ => by have := hne s h1; simp_all)
  have := hguard15 A
  have := hguard15 B
  omega
end Step_5
open Step_5

set_option chain.relativeProofNames true in
#chain_step QuorumPred2 : etcd_raft_v3 => etcd_raft_v5
  preserve [LogInv, MoreThanOneLeaderInv, ElectionSafetyInv, LogMatchingInv, QuorumLogInv, MoreUpToDateCorrectInv, LeaderCompletenessInv, CommittedIsDurableInv, NumericDomains] from [LogInv, MoreThanOneLeaderInv, ElectionSafetyInv, LogMatchingInv, QuorumLogInv, MoreUpToDateCorrectInv, LeaderCompletenessInv, CommittedIsDurableInv, NumericDomains]
  kind modify_action
  state_map s => {
      sentMsg := s.sentMsg,
      pendMsg := s.pendMsg,
      currentTerm := s.currentTerm,
      pcRole := s.pcRole,
      votedFor := s.votedFor,
      votedForDef := s.votedForDef,
      logs := s.logs,
      commitIndex := s.commitIndex,
      votesGranted := s.votesGranted,
      matchIndex := s.matchIndex,
      durTerm := s.durTerm,
      durVotedFor := s.durVotedFor,
      durVotedForDef := s.durVotedForDef,
      durLogLen := s.durLogLen,
      durLogEntries := s.durLogEntries,
      durCommitIndex := s.durCommitIndex,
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
      quorum := fun S => decide ((∀ s, TLA.FinSet.mem s S = true → TLA.FinSet.mem s th.initServer = true) ∧ TLA.FinSet.card S * 2 > TLA.FinSet.card th.initServer),
      termAt := th.termAt,
      lastTermOf := th.lastTermOf,
      initServer := th.initServer,
      nilServer := th.nilServer }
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
    Receive_HandleAppendEntriesResponse => Receive_HandleAppendEntriesResponse
    Receive_RejectAppendEntriesRequest => Receive_RejectAppendEntriesRequest
    Receive_ReturnToFollowerState => Receive_ReturnToFollowerState
    Receive_AppendEntriesAlreadyDone => Receive_AppendEntriesAlreadyDone
    Receive_ConflictAppendEntriesRequest => Receive_ConflictAppendEntriesRequest
    Receive_NoConflictAppendEntriesRequest => Receive_NoConflictAppendEntriesRequest

end
